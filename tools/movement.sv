// Combinational slice of the NES CPU. Binary ADC and SBC use the same
// adder with the operand inverted for SBC. CMP sets N from subtraction.
module movement (
    input wire [7:0] speed, fraction, limit,
    input wire [9:0] amount,
    input wire add,
    input wire [23:0] position
);
    function automatic [8:0] adc(input [7:0] a, b, input carry);
        adc = {1'b0,a} + {1'b0,b} + carry;
    endfunction

    wire [7:0] lo = amount[7:0];
    wire [7:0] hi = {6'b0,amount[9:8]};
    wire [8:0] f = adc(fraction, add ? lo : ~lo, ~add);
    wire [8:0] s = adc(speed, add ? hi : ~hi, f[8]);
    wire [8:0] cmp = adc(s[7:0], ~limit, 1'b1);
    wire [7:0] clipped = (cmp[7] == add) ? s[7:0] : limit;

    // Player movement consumes the clipped speed in sixteenths of a pixel.
    wire [7:0] whole = {{4{clipped[7]}},clipped[7:4]};
    wire [8:0] subpixel = adc(position[7:0], {clipped[3:0],4'b0}, 1'b0);
    wire [8:0] pixel = adc(position[15:8], whole, subpixel[8]);
    wire [8:0] page = adc(position[23:16], {8{whole[7]}}, pixel[8]);
    wire [23:0] result = {page[7:0],pixel[7:0],subpixel[7:0]};

    wire signed [16:0] initial_v = {speed[7],speed,fraction};
    wire signed [16:0] change = {7'b0,amount};
    wire signed [16:0] raw = add ? initial_v + change : initial_v - change;
    wire signed [8:0] q = raw[16:8];
    wire signed [8:0] bound = {limit[7],limit};
    wire signed [8:0] expected = (add ? q > bound : q < bound) ? bound : q;
    wire [23:0] offset = {{12{expected[8]}},expected[7:0],4'b0};

    always @* begin
        if ($signed(speed) >= -48 && $signed(speed) <= 48 &&
            (add ? (bound >= 1 && bound <= 48) : (bound >= -48 && bound <= -1))) begin
            assert (f[7:0] == raw[7:0]);
            assert ({clipped[7],clipped} == expected);
            assert (result == position + offset);
        end
    end
endmodule

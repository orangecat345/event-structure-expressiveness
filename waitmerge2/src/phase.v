`timescale 1ns/1ps

// Set via active-high enable with D tied high. Clear via active-low reset.
// The reset is active low. Observe the input pulse/ack contract in README.
module wm_c2(input wire a,b,rst_n,output wire q);
    wire want_set = rst_n & a & b;
    wire want_clear = ~rst_n | (~a & ~b);
    wire stable_set,stable_clear;
    delay1U confirm_set(.inR(want_set), .rst(1'b1), .outR(stable_set));
    delay1U confirm_clear(.inR(want_clear), .rst(1'b1), .outR(stable_clear));
    wire sn = ~(want_set & stable_set);
    wire rn = ~(want_clear & stable_clear);
    LAHRNQV2_140P9T35R state(.D(1'b1),.E(~sn),.RDN(rn),.Q(q));
endmodule

// Same pin order and active-low reset as cWaitMerge2_1b.
// One positive edge per input per round. No re-entry before i_freeNext.
// The sender holds data0 through acceptance. See README for timing obligations.
module cWaitMerge2_C_1b(
    input wire i_drive0, i_data0_1,
    output wire o_free0,
    input wire i_drive1, i_data1_1,
    output wire o_free1,
    input wire rst,
    output wire o_driveNext, o_data_1,
    input wire i_freeNext
);
    wire phase0, phase1, joined, aligned, delayed;
    // Acknowledgement releases the senders. Do not toggle the inputs on ack.
    contTap t0 (.trig(i_drive0), .req(phase0), .rst(rst));
    contTap t1 (.trig(i_drive1), .req(phase1), .rst(rst));
    wm_c2 join_cell (.a(phase0), .b(phase1), .rst_n(rst), .q(joined));

    // Both rising and falling transitions must generate one positive pulse.
    // Physical delay elements required. Never replace these paths by ideal wires.
    (* dont_touch="true" *) delay6U align_req (.inR(joined), .outR(aligned), .rst(rst));
    (* dont_touch="true" *) delay6U pulse_width (.inR(aligned), .outR(delayed), .rst(rst));
    wire strobe = rst & (aligned ^ delayed);
    BUFV8_140P9T35R out_buf(.I(strobe), .Z(o_driveNext));
    assign o_free0 = i_freeNext;
    assign o_free1 = i_freeNext;
    assign o_data_1 = i_data0_1; // input 1 participates only in synchronization
endmodule

// Generated from the verified receive-before-barrier fragment by steps.py.
// This is a single event relation, NOT a pulse catcher or a delay model.
// Legal input: fresh ONE-HOT arrival; idle; take while valid; or common
// return after take. Each action occupies its own step. Caller holds state.
// Initially q, data and sent are zero. Payload is sampled on the selected input.

module gather2_pair #(parameter W=1, parameter CLEAR_ON_TAKE=0) (
  input wire [1:0] q, arrive,
  input wire [W-1:0] data, payload,
  input wire sent, take, reset_round,
  output wire [1:0] next_q,
  output wire [W-1:0] next_data, result,
  output wire next_sent, valid, fire
);
  wire [1:0] step;
  assign step[0] = q[0] ^ (| (arrive & 2'd3));
  assign step[1] = q[1] | (| (arrive & 2'd3));
  assign valid = !sent && (q == 2'd2);
  assign result = data;
  assign fire = !sent && !valid && (|arrive) && (step == 2'd2);
  assign next_q = reset_round ? '0 : step;
  assign next_sent = reset_round ? 1'b0 : (sent || take);
  assign next_data = (reset_round || (CLEAR_ON_TAKE && take)) ?
                      '0 : (arrive[0] ? payload : data);
endmodule

module gather2_private #(parameter W=1, parameter CLEAR_ON_TAKE=0) (
  input wire [1:0] q, arrive,
  input wire [W-1:0] data, payload,
  input wire sent, take, reset_round,
  output wire [1:0] next_q,
  output wire [W-1:0] next_data, result,
  output wire next_sent, valid, fire
);
  wire [1:0] step;
  assign step[0] = q[0] ^ (| (arrive & 2'd1));
  assign step[1] = q[1] ^ (| (arrive & 2'd2));
  assign valid = !sent && (q == 2'd3);
  assign result = data;
  assign fire = !sent && !valid && (|arrive) && (step == 2'd3);
  assign next_q = reset_round ? '0 : step;
  assign next_sent = reset_round ? 1'b0 : (sent || take);
  assign next_data = (reset_round || (CLEAR_ON_TAKE && take)) ?
                      '0 : (arrive[0] ? payload : data);
endmodule

module gather6_triple #(parameter W=1, parameter CLEAR_ON_TAKE=0) (
  input wire [5:0] q, arrive,
  input wire [W-1:0] data, payload,
  input wire sent, take, reset_round,
  output wire [5:0] next_q,
  output wire [W-1:0] next_data, result,
  output wire next_sent, valid, fire
);
  wire [5:0] step;
  assign step[0] = q[0] ^ (| (arrive & 6'd3));
  assign step[1] = q[1] ^ (| (arrive & 6'd6));
  assign step[2] = q[2] | (| (arrive & 6'd7));
  assign step[3] = q[3] ^ (| (arrive & 6'd24));
  assign step[4] = q[4] ^ (| (arrive & 6'd48));
  assign step[5] = q[5] | (| (arrive & 6'd56));
  assign valid = !sent && (q == 6'd36);
  assign result = data;
  assign fire = !sent && !valid && (|arrive) && (step == 6'd36);
  assign next_q = reset_round ? '0 : step;
  assign next_sent = reset_round ? 1'b0 : (sent || take);
  assign next_data = (reset_round || (CLEAR_ON_TAKE && take)) ?
                      '0 : (arrive[0] ? payload : data);
endmodule

module gather6_pair #(parameter W=1, parameter CLEAR_ON_TAKE=0) (
  input wire [5:0] q, arrive,
  input wire [W-1:0] data, payload,
  input wire sent, take, reset_round,
  output wire [5:0] next_q,
  output wire [W-1:0] next_data, result,
  output wire next_sent, valid, fire
);
  wire [5:0] step;
  assign step[0] = q[0] ^ (| (arrive & 6'd3));
  assign step[1] = q[1] | (| (arrive & 6'd3));
  assign step[2] = q[2] ^ (| (arrive & 6'd12));
  assign step[3] = q[3] | (| (arrive & 6'd12));
  assign step[4] = q[4] ^ (| (arrive & 6'd48));
  assign step[5] = q[5] | (| (arrive & 6'd48));
  assign valid = !sent && (q == 6'd42);
  assign result = data;
  assign fire = !sent && !valid && (|arrive) && (step == 6'd42);
  assign next_q = reset_round ? '0 : step;
  assign next_sent = reset_round ? 1'b0 : (sent || take);
  assign next_data = (reset_round || (CLEAR_ON_TAKE && take)) ?
                      '0 : (arrive[0] ? payload : data);
endmodule

module gather6_private #(parameter W=1, parameter CLEAR_ON_TAKE=0) (
  input wire [5:0] q, arrive,
  input wire [W-1:0] data, payload,
  input wire sent, take, reset_round,
  output wire [5:0] next_q,
  output wire [W-1:0] next_data, result,
  output wire next_sent, valid, fire
);
  wire [5:0] step;
  assign step[0] = q[0] ^ (| (arrive & 6'd1));
  assign step[1] = q[1] ^ (| (arrive & 6'd6));
  assign step[2] = q[2] | (| (arrive & 6'd6));
  assign step[3] = q[3] ^ (| (arrive & 6'd24));
  assign step[4] = q[4] ^ (| (arrive & 6'd48));
  assign step[5] = q[5] | (| (arrive & 6'd56));
  assign valid = !sent && (q == 6'd37);
  assign result = data;
  assign fire = !sent && !valid && (|arrive) && (step == 6'd37);
  assign next_q = reset_round ? '0 : step;
  assign next_sent = reset_round ? 1'b0 : (sent || take);
  assign next_data = (reset_round || (CLEAR_ON_TAKE && take)) ?
                      '0 : (arrive[0] ? payload : data);
endmodule

module gather9_triple #(parameter W=1, parameter CLEAR_ON_TAKE=0) (
  input wire [8:0] q, arrive,
  input wire [W-1:0] data, payload,
  input wire sent, take, reset_round,
  output wire [8:0] next_q,
  output wire [W-1:0] next_data, result,
  output wire next_sent, valid, fire
);
  wire [8:0] step;
  assign step[0] = q[0] ^ (| (arrive & 9'd3));
  assign step[1] = q[1] ^ (| (arrive & 9'd6));
  assign step[2] = q[2] | (| (arrive & 9'd7));
  assign step[3] = q[3] ^ (| (arrive & 9'd24));
  assign step[4] = q[4] ^ (| (arrive & 9'd48));
  assign step[5] = q[5] | (| (arrive & 9'd56));
  assign step[6] = q[6] ^ (| (arrive & 9'd192));
  assign step[7] = q[7] ^ (| (arrive & 9'd384));
  assign step[8] = q[8] | (| (arrive & 9'd448));
  assign valid = !sent && (q == 9'd292);
  assign result = data;
  assign fire = !sent && !valid && (|arrive) && (step == 9'd292);
  assign next_q = reset_round ? '0 : step;
  assign next_sent = reset_round ? 1'b0 : (sent || take);
  assign next_data = (reset_round || (CLEAR_ON_TAKE && take)) ?
                      '0 : (arrive[0] ? payload : data);
endmodule

module gather9_pair #(parameter W=1, parameter CLEAR_ON_TAKE=0) (
  input wire [8:0] q, arrive,
  input wire [W-1:0] data, payload,
  input wire sent, take, reset_round,
  output wire [8:0] next_q,
  output wire [W-1:0] next_data, result,
  output wire next_sent, valid, fire
);
  wire [8:0] step;
  assign step[0] = q[0] ^ (| (arrive & 9'd3));
  assign step[1] = q[1] | (| (arrive & 9'd3));
  assign step[2] = q[2] ^ (| (arrive & 9'd12));
  assign step[3] = q[3] | (| (arrive & 9'd12));
  assign step[4] = q[4] ^ (| (arrive & 9'd48));
  assign step[5] = q[5] | (| (arrive & 9'd48));
  assign step[6] = q[6] ^ (| (arrive & 9'd192));
  assign step[7] = q[7] ^ (| (arrive & 9'd384));
  assign step[8] = q[8] | (| (arrive & 9'd448));
  assign valid = !sent && (q == 9'd298);
  assign result = data;
  assign fire = !sent && !valid && (|arrive) && (step == 9'd298);
  assign next_q = reset_round ? '0 : step;
  assign next_sent = reset_round ? 1'b0 : (sent || take);
  assign next_data = (reset_round || (CLEAR_ON_TAKE && take)) ?
                      '0 : (arrive[0] ? payload : data);
endmodule

module gather9_private #(parameter W=1, parameter CLEAR_ON_TAKE=0) (
  input wire [8:0] q, arrive,
  input wire [W-1:0] data, payload,
  input wire sent, take, reset_round,
  output wire [8:0] next_q,
  output wire [W-1:0] next_data, result,
  output wire next_sent, valid, fire
);
  wire [8:0] step;
  assign step[0] = q[0] ^ (| (arrive & 9'd1));
  assign step[1] = q[1] ^ (| (arrive & 9'd6));
  assign step[2] = q[2] | (| (arrive & 9'd6));
  assign step[3] = q[3] ^ (| (arrive & 9'd24));
  assign step[4] = q[4] ^ (| (arrive & 9'd48));
  assign step[5] = q[5] | (| (arrive & 9'd56));
  assign step[6] = q[6] ^ (| (arrive & 9'd192));
  assign step[7] = q[7] ^ (| (arrive & 9'd384));
  assign step[8] = q[8] | (| (arrive & 9'd448));
  assign valid = !sent && (q == 9'd293);
  assign result = data;
  assign fire = !sent && !valid && (|arrive) && (step == 9'd293);
  assign next_q = reset_round ? '0 : step;
  assign next_sent = reset_round ? 1'b0 : (sent || take);
  assign next_data = (reset_round || (CLEAR_ON_TAKE && take)) ?
                      '0 : (arrive[0] ? payload : data);
endmodule

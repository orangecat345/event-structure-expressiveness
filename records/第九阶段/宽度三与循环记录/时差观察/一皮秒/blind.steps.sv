   end else if($test$plusargs("new1") || $test$plusargs("focus1")) begin : prediction_inputs
     reg [63:0] plan [0:12287];
     integer ia,ib,is,ix,iy,dt;
     $readmemh("../planned.mem",plan);
     for(j=0;j<12288;j=j+1) if($test$plusargs("new1") || (j%16==0)) begin
        ia=plan[j][63:52];
        ib=plan[j][51:40];
        is=plan[j][39:24]; is=is-32768;
        dt=plan[j][23:8]; dt=dt-1;
        ix=plan[j][1]; iy=plan[j][0];
        if(dt<0) tx(7,is,ia,ib,0,ix[0],iy[0]);
        else tx(6,is,ia,ib,(is<0 ? -is : is)+dt,ix[0],iy[0]);
     end

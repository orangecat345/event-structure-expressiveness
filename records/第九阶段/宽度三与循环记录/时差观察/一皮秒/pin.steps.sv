   end else if($test$plusargs("late1")) begin
     // Four stable reference vectors, then the full 1 ps late-data grid.
     for(i=0;i<4;i=i+1) tx(1,0,2000,2000,0,i[1],i[0]);
     for(j=0;j<=1200;j=j+1)
       for(i=0;i<4;i=i+1) tx(6,0,2000,2000,j,i[1],i[0]);
   end else if($test$plusargs("pulse1")) begin
     for(j=50;j<500;j=j+1)
       for(i=0;i<4;i=i+1) begin
         tx(5,0,j,j,0,i[1],i[0]);
         tx(5,10000,j,j,0,i[1],i[0]);
         tx(5,-10000,j,j,0,i[1],i[0]);
       end
   end else if($test$plusargs("gap1")) begin
     for(j=0;j<=500;j=j+1)
       for(i=0;i<4;i=i+1) begin
         tx(1, 500+j,500,500,0,i[1],i[0]);
         tx(1,-500-j,500,500,0,i[1],i[0]);
         tx(3, 1000+j,1000,2000,0,i[1],i[0]);
         tx(3,-1000-j,2000,1000,0,i[1],i[0]);
         tx(3, 2000+j,2000,500,0,i[1],i[0]);
         tx(3,-2000-j,500,2000,0,i[1],i[0]);
       end
   end else if($test$plusargs("focus1")) begin
     tx(1,0,2000,2000,0,0,0);
     tx(6,0,2000,2000,1200,1,0);
     tx(1,0,2000,2000,0,1,1);
     tx(6,0,2000,2000,1200,0,1);
     for(j=236;j<=256;j=j+1) begin
       tx(6,0,2000,2000,j,0,1);
       tx(6,0,2000,2000,j,1,0);
     end
     for(j=556;j<=606;j=j+1) begin
       tx(6,0,2000,2000,j,0,1);
       tx(6,0,2000,2000,j,1,0);
     end

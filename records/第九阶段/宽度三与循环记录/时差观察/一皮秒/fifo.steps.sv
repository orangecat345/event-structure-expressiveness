    end else if($test$plusargs("skew1")) begin
       for(j=-750;j<=750;j=j+1)
         for(i=0;i<4;i=i+1) begin
           cold(); tx(1,j,0,i[0],i[1]);
         end
    end else if($test$plusargs("focus1")) begin
       for(j=350;j<=620;j=j+1) begin
         cold(); tx(1,j,0,0,1);
       end

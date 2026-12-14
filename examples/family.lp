parent alice bob.
parent alice clara.
parent bob dana.
ancestor X Y :- parent X Y.
ancestor X Y :- parent X Z, ancestor Z Y.

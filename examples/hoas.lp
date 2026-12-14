% Dunchev et al., LPAR 2015, Example 1 (adapted).
of (app M N) B :- of M (arr A B), of N A.
of (lam F) (arr A B) :- pi x\ of x A => of (F x) B.
cbn (lam F) (lam F).
cbn (app (lam F) N) M :- cbn (F N) M.

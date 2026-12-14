type bob person.
type alice person.
type child person -> person -> o.
type apply (person -> person -> o) -> person -> person -> o.
child bob alice.
apply P X Y :- P X Y.

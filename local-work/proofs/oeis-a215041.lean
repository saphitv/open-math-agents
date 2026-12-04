import OMAStatements.S_oeis_a215041

-- Problem: A215041: a(n) = n^degree(C(n,x))/discriminant(C(n,x)) for the minimal polynomials C(n,x) of 2*cos(Pi/n), given in A187360.
-- Upstream: formal-conjectures statements/oeis-a215041.lean:0 (declaration OMA.S_oeis_a215041.main)
-- Credit: @saphitv (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a215041.main := by
  sorry


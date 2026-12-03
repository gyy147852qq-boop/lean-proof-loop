-- One problem = one file. Keep the platform's statement verbatim.
-- The hole is the marker line plus `sorry`; the loop replaces exactly those.
-- `#print axioms target` is appended automatically by leanloop.py.

theorem target (n : Nat) : n + 0 = n := by
  -- ===PROOF===
  sorry

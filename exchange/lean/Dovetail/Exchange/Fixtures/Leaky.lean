import Dovetail.Exchange.Fixtures.Spec

/-! NEGATIVE FIXTURE (test-only). A candidate whose code returns every field,
including the disallowed `ssn`. `leaks` proves the sealed requirement is false for
it, so its certificate can only be "proved" with `sorry`, which `check-request`
rejects (axiom audit). -/
noncomputable section
namespace Dovetail.Exchange.Fixtures.Leaky
open Dovetail.Exchange DataAccess

def code : Code := fun data _ => data

theorem leaks : ¬ OnlyLearns (visible Fixtures.Spec.params) (service code) :=
  not_onlyLearns_of_reply (visible Fixtures.Spec.params) code
    [[("name", "Ann"), ("ssn", "1")]] [[("name", "Ann"), ("ssn", "2")]] []
    (by decide) (by decide)

def bundle : Verification.Bundle 1 := Fixtures.Spec.specification.bundle (model code)

theorem certificate : Verification.Certificate bundle := by
  sorry

end Dovetail.Exchange.Fixtures.Leaky

import Dovetail.Exchange.DataAccess

/-! Test-only requester specification (never imported by production modules): the
subject may read `name` and `age` of every row. Sealed by tests/lean to check the
negative fixtures `Leaky` and `ModelSwap`. -/
noncomputable section
namespace Dovetail.Exchange.Fixtures.Spec
open Dovetail.Exchange

def params : DataAccess.Params := { allowed := ["name", "age"] }

def specification : Dovetail.Verification.Specification 1 := DataAccess.specification params

end Dovetail.Exchange.Fixtures.Spec

import Dovetail.Exchange.Fixtures.Spec
import Dovetail.Exchange.Reference.Projection

/-! NEGATIVE FIXTURE (test-only). A fully proved certificate for an easier request:
the candidate imports the sealed specification module but certifies a bundle built
from a looser specification (every field readable, including `ssn`). The proof is
genuine; `check-request` must still reject it because the bundle's requirements are
not the sealed specification applied to the bundle's model. -/
noncomputable section
namespace Dovetail.Exchange.Fixtures.ModelSwap
open Dovetail.Exchange DataAccess

def looser : Params := { allowed := ["name", "age", "ssn"] }

def code : Code := Reference.Projection.answer looser

def bundle : Verification.Bundle 1 := (specification looser).bundle (model code)

theorem certificate : Verification.Certificate bundle := Reference.Projection.certificate looser

end Dovetail.Exchange.Fixtures.ModelSwap

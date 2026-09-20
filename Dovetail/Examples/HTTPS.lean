import Dovetail.Examples.TLSRecords
import Dovetail.Primitives.Interface
import Mathlib.Data.Fin.VecNotation

namespace Dovetail.Examples.HTTPS
set_option maxRecDepth 16384
set_option maxHeartbeats 0
structure Certificate where
  bankName : Bool
  bankKey : Bool
  trusted : Bool
  deriving DecidableEq, Repr
structure Token where
  bankKey : Bool
  nonce : Bool
  alpn : Bool
  deriving DecidableEq, Repr

def certificates : Fin 3 → Certificate :=
  ![⟨true, true, true⟩, ⟨false, false, true⟩, ⟨true, false, false⟩]
/-- The ideal signing/Finished registry: bank runs use the required application
    protocol; the adversary owns the other key. -/
def tokens : Fin 7 → Option Token :=
  ![some ⟨true, false, false⟩, some ⟨true, true, false⟩,
    some ⟨false, false, false⟩, some ⟨false, false, true⟩,
    some ⟨false, true, false⟩, some ⟨false, true, true⟩, none]

def tokenMatches (token : Option Token) (cert : Certificate) (nonce alpn : Bool) : Bool :=
  token == some ⟨cert.bankKey, nonce, alpn⟩
def accepts (checkName : Bool) (cert : Certificate) (nonce alpn : Bool)
    (signature finished : Option Token) : Bool :=
  cert.trusted && (!checkName || cert.bankName) && !alpn &&
    tokenMatches signature cert nonce alpn && tokenMatches finished cert nonce alpn

theorem matching_server_run : ∀ (c : Fin 3) (nonce alpn : Bool) (sig fin : Fin 7),
    accepts true (certificates c) nonce alpn (tokens sig) (tokens fin) = true →
    (certificates c).bankKey = true ∧ alpn = false ∧
    tokens sig = some ⟨true, nonce, false⟩ ∧ tokens fin = some ⟨true, nonce, false⟩ := by decide

theorem honest_acceptance (nonce : Bool) :
    accepts true (certificates 0) nonce false
      (some ⟨true, nonce, false⟩) (some ⟨true, nonce, false⟩) = true := by
  cases nonce <;> decide

theorem hostname_check_required :
    accepts false (certificates 1) false false (tokens 2) (tokens 2) = true ∧
    accepts true (certificates 1) false false (tokens 2) (tokens 2) = false := by decide

theorem changed_nonce_rejected : ∀ (nonce : Bool),
    accepts true (certificates 0) (!nonce) false
      (some ⟨true, nonce, false⟩) (some ⟨true, nonce, false⟩) = false := by decide
end Dovetail.Examples.HTTPS

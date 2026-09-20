import Dovetail.Examples.HTTPS
import Dovetail.Properties.Trace

namespace Dovetail.Examples.HTTPS

/-- The ideal service is the only producer of running events. A token becomes
    available to clients only after that event. Commands model arbitrary delivery. -/
inductive HandshakeEvent where
  | running (token : Token)
  | commit (token : Token)
  | idle
  deriving DecidableEq

inductive Command where
  | server (nonce : Bool)
  | client (certificate : Fin 3) (nonce alpn : Bool) (signature finished : Option Token)
  | idle

/-- A finite trace records actual events, not a static token universe. -/
def handshakeStep (events : List HandshakeEvent) : Command → List HandshakeEvent
  | .server nonce => events ++ [.running ⟨true, nonce, false⟩]
  | .client cert nonce alpn sig fin =>
      let token : Token := ⟨true, nonce, false⟩
      if accepts true (certificates cert) nonce alpn sig fin &&
          decide (HandshakeEvent.running token ∈ events) then
        events ++ [.commit token]
      else events ++ [.idle]
  | .idle => events ++ [.idle]

def handshakeRun (commands : List Command) : List HandshakeEvent :=
  commands.foldl handshakeStep []

/-- Every commit has a prior actual server event. Lists use chronological order. -/
def Correspondence (events : List HandshakeEvent) : Prop :=
  ∀ (before after : List HandshakeEvent) token,
    events = before ++ .commit token :: after → .running token ∈ before

private theorem correspondence_append (events : List HandshakeEvent)
    (h : Correspondence events) (event : HandshakeEvent)
    (issued : ∀ token, event = .commit token → .running token ∈ events) :
    Correspondence (events ++ [event]) := by
  intro before after token he
  rcases List.append_eq_append_iff.mp he with ⟨tail, h₁, h₂⟩ | ⟨tail, h₁, h₂⟩
  · have ht : tail = [] := by
      have hl := congrArg List.length h₂
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      exact List.length_eq_zero_iff.mp (by omega)
    subst tail
    simp only [List.append_nil] at h₁
    subst before
    exact issued token (by simpa using congrArg List.head? h₂)
  · cases tail with
    | nil =>
      simp only [List.append_nil] at h₁
      subst events
      exact issued token (by simpa using (congrArg List.head? h₂).symm)
    | cons x xs =>
      have hx : HandshakeEvent.commit token = x := (List.cons.inj h₂).1
      subst x
      exact h before xs token h₁

theorem handshakeStep_correspondence (events : List HandshakeEvent)
    (h : Correspondence events) (command : Command) :
    Correspondence (handshakeStep events command) := by
  cases command with
  | server nonce => exact correspondence_append events h _ (by intro token he; cases he)
  | idle => exact correspondence_append events h _ (by intro token he; cases he)
  | client cert nonce alpn sig fin =>
    simp only [handshakeStep]
    split
    · rename_i accepted
      apply correspondence_append events h
      intro token he
      cases he
      simpa using (show accepts true (certificates cert) nonce alpn sig fin = true ∧
        HandshakeEvent.running ⟨true, nonce, false⟩ ∈ events from by simpa using accepted).2
    · exact correspondence_append events h _ (by intro token he; cases he)

theorem matching_prior_server_event (commands : List Command) :
    Correspondence (handshakeRun commands) := by
  have fold : ∀ (cmds : List Command) (events : List HandshakeEvent), Correspondence events → Correspondence (cmds.foldl handshakeStep events) := by
    intro cmds
    induction cmds with
    | nil => intro events h; exact h
    | cons cmd rest ih => intro events h; exact ih _ (handshakeStep_correspondence events h cmd)
  exact fold commands [] (by intro before after token he; simp at he)
end Dovetail.Examples.HTTPS

import Dovetail.Coupling

noncomputable section
namespace Dovetail.Properties
variable {X Y U V : Type}

/-- Shared randomness gives an explicit coupling with both exact marginals. -/
def sharedCoupling {Seed : Type} (p : PMF Seed) (f : Seed → X) (g : Seed → Y)
    (R : X → Y → Prop) (related : ∀ seed ∈ p.support, R (f seed) (g seed)) :
    Coupling (p.map f) (p.map g) R where
  joint := p.map (fun seed => (f seed, g seed))
  left := by rw [PMF.map_comp]; rfl
  right := by rw [PMF.map_comp]; rfl
  related z hz := by
    obtain ⟨seed, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact related seed hs

/-- Compose relational proofs through actual bind, including adaptive branches.
    The next relation may differ from the initial relation (for finite phases). -/
def Coupling.bind {p : PMF X} {q : PMF Y} {R : X → Y → Prop}
    (c : Coupling p q R) (left : X → PMF U) (right : Y → PMF V) (T : U → V → Prop)
    (next : ∀ x y, R x y → Coupling (left x) (right y) T) :
    Coupling (p.bind left) (q.bind right) T := by
  classical
  let kernel : X × Y → PMF (U × V) := fun z =>
    if h : R z.1 z.2 then (next z.1 z.2 h).joint
    else (left z.1).bind (fun u => (right z.2).map (fun v => (u, v)))
  have hl : ∀ z, (kernel z).map Prod.fst = left z.1 := by
    intro z
    dsimp [kernel]
    split
    · exact (next _ _ _).left
    · simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      change (left z.1).bind (fun u => (right z.2).map (Function.const V u)) = _
      simp only [PMF.map_const, PMF.bind_pure]
  have hr : ∀ z, (kernel z).map Prod.snd = right z.2 := by
    intro z
    dsimp [kernel]
    split
    · exact (next _ _ _).right
    · simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      change (left z.1).bind (fun _ => (right z.2).map id) = _
      rw [PMF.map_id, PMF.bind_const]
  refine ⟨c.joint.bind kernel, ?_, ?_, ?_⟩
  · rw [PMF.map_bind]
    simp_rw [hl]
    change c.joint.bind (left ∘ Prod.fst) = _
    rw [← PMF.bind_map, c.left]
  · rw [PMF.map_bind]
    simp_rw [hr]
    change c.joint.bind (right ∘ Prod.snd) = _
    rw [← PMF.bind_map, c.right]
  · intro z hz
    obtain ⟨w, hw, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    have related := c.related w hw
    have hh : kernel w = (next w.1 w.2 related).joint := dif_pos related
    rw [hh] at hz
    exact (next w.1 w.2 related).related z hz
end Dovetail.Properties

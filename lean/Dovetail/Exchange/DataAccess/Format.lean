import Dovetail.Exchange.DataAccess

/-! The executor's data format as a compile-time obligation.

The executor feeds a data-access package one JSON object (`{"dataset": [...], "queries": [...]}`),
and the trusted glue `Dovetail.Exchange.DataAccess.Exec.serve` decodes it into the canonical
`Dataset` (rows of string fields) and `Query` before calling the package's `code : Code`. A proof
says something about the bytes that are actually run only if

1. the specification is stated over that canonical model (`OnExecutorFormat`): any model that
   satisfies it is `model code` for some `code : Code`. A specification that models rows with its
   own types (say, a numeric salary) does not have this property, so its proofs say nothing about
   how the real strings are decoded; and
2. the package's certified bundle is the specification applied to `model code` for the very `code`
   the entrypoint serves (checked by `rfl`).

The gateway checks both by compiling a generated module, for every package the executor would run
(see `pxc.lean.toolkit.executor_format_check`). Both checks are decided at compile time.

`entitles f` is the generic request "the subject learns only `f` of the dataset, and can obtain
it", already on the executor format; requesters with a custom entitlement should use it. -/
noncomputable section
namespace Dovetail.Exchange.DataAccess
open Dovetail.Protocol Dovetail.Verification

/-- The requirement that pins a candidate model to the executor's format. -/
def fixedModel (M : Model 1) : Requirement M :=
  ⟨"data-access/fixed-model", ∃ code : Code, M = model code⟩

/-- Every model satisfying `S` is the canonical model of some executable `code`. -/
def OnExecutorFormat (S : Specification 1) : Prop :=
  ∀ M, Certificate (S.bundle M) → ∃ code : Code, M = model code

/-- A specification whose first requirement states `∃ code : Code, M = model code` (under any name:
names are for reporting only) is on the executor format. Checked as
`onExecutorFormat_of_head _ fun _ => ⟨_, _, rfl⟩`, which elaborates only if the requirement list is
definitionally `⟨name, ∃ code : Code, M = model code⟩ :: _`. -/
theorem onExecutorFormat_of_head (S : Specification 1)
    (head : ∀ M, ∃ (name : String) (rest : List (Requirement M)),
      S.requirements M = ⟨name, ∃ code : Code, M = model code⟩ :: rest) : OnExecutorFormat S := by
  intro M cert
  obtain ⟨name, rest, h⟩ := head M
  have mem : (⟨name, ∃ code : Code, M = model code⟩ : Requirement M) ∈ (S.bundle M).requirements := by
    show _ ∈ S.requirements M
    rw [h]
    exact List.mem_cons_self
  exact cert _ mem

/-- The request "the subject learns only `f` of the provider's dataset, and can obtain it exactly",
on the executor format. -/
def entitles {K : Type} (f : Dataset → K) : Specification 1 where
  requirements M :=
    [fixedModel M,
     ⟨"data-access/only-learns", ∀ code : Code, M = model code → OnlyLearns f (service code)⟩,
     ⟨"data-access/delivers", ∀ code : Code, M = model code → Delivers f (service code)⟩]
  nonempty _ := by simp
  unique_names _ := by simp [fixedModel]

theorem entitles_onExecutorFormat {K : Type} (f : Dataset → K) : OnExecutorFormat (entitles f) :=
  onExecutorFormat_of_head _ fun _ => ⟨_, _, rfl⟩

/-- How a candidate discharges `entitles f`: prove the two properties of its code. -/
theorem entitles_certificate_of {K : Type} (f : Dataset → K) (code : Code)
    (only : OnlyLearns f (service code)) (delivers : Delivers f (service code)) :
    Certificate ((entitles f).bundle (model code)) := by
  intro r hr
  simp only [Specification.bundle, entitles, fixedModel, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨code, rfl⟩
  · intro c hc
    rw [← model_injective hc]
    exact only
  · intro c hc
    rw [← model_injective hc]
    exact delivers

/-- The library's own requests are on the executor format. -/
theorem specification_onExecutorFormat (p : Params) : OnExecutorFormat (specification p) :=
  onExecutorFormat_of_head _ fun _ => ⟨_, _, rfl⟩

end Dovetail.Exchange.DataAccess

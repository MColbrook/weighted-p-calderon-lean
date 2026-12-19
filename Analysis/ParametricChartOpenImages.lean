module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic

/-! Open physical images of genuine parametrized chart pieces, retaining
the SAME height. An actual partial homeomorphism and the exact coordinate
range identity prove openness; no open-image certificate is assumed. This
small generic topology lemma is discharged by the genuine source face
coordinates in the paired physical collar construction. New Codex AI
Codex AI; Mathlib partial-homeomorphism attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem isOpen_parametric_chart_time_image
    {P Q Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    (E : Q × ℝ → Y) (e : OpenPartialHomeomorph (P × ℝ) Y)
    (C : Q × ℝ → P × ℝ) (U : Set (Q × ℝ)) (S : Set (P × ℝ))
    (hS : IsOpen S) (hSs : S ⊆ e.source) (hImage : C '' U=S)
    (hTime : ∀ q : Q × ℝ,(C q).2=q.2)
    (hEq : ∀ q∈U,E q=e (C q)) (a b : ℝ) :
    IsOpen (E '' (U ∩ {q | q.2∈Ioo a b})) := by
  have hSet : E '' (U ∩ {q | q.2∈Ioo a b})=
      e '' (S ∩ {q | q.2∈Ioo a b}) := by
    ext z
    constructor
    · rintro ⟨q,⟨hqU,hqTime⟩,rfl⟩
      refine ⟨C q,⟨?_,?_⟩,(hEq q hqU).symm⟩
      · rw [←hImage]
        exact mem_image_of_mem C hqU
      · change (C q).2∈Ioo a b
        rw [hTime q]
        exact hqTime
    · rintro ⟨p,⟨hpS,hpTime⟩,rfl⟩
      have hpImage : p∈C '' U := by rwa [hImage]
      obtain ⟨q,hqU,hCq⟩ := hpImage
      have ht : q.2=p.2 := by
        have he := congrArg (fun p : P × ℝ => p.2) hCq
        rwa [hTime q] at he
      refine ⟨q,⟨hqU,?_⟩,?_⟩
      · change q.2∈Ioo a b
        rwa [ht]
      · rw [hEq q hqU,hCq]
  rw [hSet]
  exact e.isOpen_image_of_subset_source (hS.inter (isOpen_Ioo.preimage continuous_snd))
    (fun _ hp => hSs hp.1)

end WeightedCalderon.GreenSource

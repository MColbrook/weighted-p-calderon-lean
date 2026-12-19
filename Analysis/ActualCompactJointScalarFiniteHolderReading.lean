module
public import ActualZeroPreservingCompactSmoothExtension
public import FiniteOrderActualHolderComposition
/-! Actual Ck and same-exponent top-jet Holder readings of a jointly smooth
scalar on its actual open room. A true compact smooth outer extension and
the reviewed all-finite actual composition calculus derive the reading;
all real derivatives agree on a genuine OPEN matching neighborhood.
Codex AI; attributed project/Mathlib cutoff and finite calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem exists_actual_finite_holder_joint_scalar_reading_on_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (k : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (g : E → F) (hg : ContDiff ℝ k g) (Cg a : ℝ≥0)
    (ha : 0 < a) (ha1 : a ≤ 1) (hDg : HolderOnWith Cg a (iteratedFDeriv ℝ k g) K)
    (f : F → ℝ) (O : Set F) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (hRange : MapsTo g K O) :
    ∃ (v : E → ℝ) (C : ℝ≥0) (V : Set E),
      ContDiff ℝ k v ∧ HolderOnWith C a (iteratedFDeriv ℝ k v) K ∧
      IsOpen V ∧ K ⊆ V ∧ MapsTo g V O ∧ EqOn v (f ∘ g) V := by
  have hImage : IsCompact (g '' K) := hK.image hg.continuous
  have hImageO : g '' K ⊆ O := by
    rintro y ⟨x,hx,rfl⟩
    exact hRange hx
  have hf0 : ContDiffOn ℝ ∞ (fun y => f y-f 0) O := hf.sub contDiffOn_const
  have hZero : (fun y => f y-f 0) 0=0 := sub_self _
  obtain ⟨Φ,hΦ,hΦc,hΦ0,U,hU,hKU,hUO,hEq⟩ :=
    exists_actual_compact_smooth_zero_preserving_extension_near_compact
      hO hImage hImageO hf0 hZero
  let Outer : F → ℝ := fun y => Φ y+f 0
  have hOuter : ContDiff ℝ ∞ Outer := hΦ.add contDiff_const
  let v := Outer ∘ g
  let V := g ⁻¹' U
  have hV : IsOpen V := hU.preimage hg.continuous
  have hKV : K ⊆ V := fun x hx => hKU (mem_image_of_mem g hx)
  obtain ⟨C,hC⟩ :=
    exists_actual_finite_order_comp_top_jet_holder
      k K hK hConv g Outer hg (hOuter.of_le (by simp)) Cg a ha1 hDg
  refine ⟨v,C,V,(hOuter.of_le (by simp)).comp hg,hC,hV,hKV,
    (fun x hx => hUO hx),?_⟩
  intro x hx
  change Φ (g x)+f 0=f (g x)
  rw [hEq hx]
  ring

end WeightedCalderon.CriticalRegularity

module

public import UniformLocalSourceSmooth
public import UniformLocalSourcePositive
public import PhysicalCompactRepresentation
public import UniformPhysicalKernelPositivity

/-! A genuinely constructed local uniformly noncritical Dirichlet inverse
kernel, before its diagonal point-source law. The actual unshifted
Lax-Milgram inverse supplies every source equation and symmetry premise;
the actual cover, joint smoothness, symmetry, nonnegativity, measurability
and full compact off-pole source representation are proved. No native
inverse regularity or desired kernel certificate is an input. Includes
all real p>1 and dimension two. The diagonal law is a subsequent proof.
New assembly: Codex AI; actual source operator by
Codex AI, with attribution in UniformLocalSource. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)
local notation "S" => uniformDJSource (n := m+1) Ω (Nat.succ_pos m) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a
  hγ ha hlo hhi halo hahi
local notation "I" => uniformDJSourceH1 (n := m+1) Ω (Nat.succ_pos m) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a
  hγ ha hlo hhi halo hahi

 theorem uniformDJSourceH1_smoothTest
    (F : DerivLp (m+1) 2 (Ω : Set (Space (m+1)))) (ψ : SmoothTest Ω) :
    (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (I F) y),
      gradient (ψ : Space (m+1) → ℝ) y⟫_ℝ ∂domainMeasure Ω) =
      ∫ y, F y * ψ y ∂domainMeasure Ω := by
  let φ : TestFunctionOn (m+1) (Ω : Set (Space (m+1))) :=
    ⟨⟨ψ,ψ.contDiff,ψ.hasCompactSupport,subset_univ _⟩,ψ.tsupport_subset⟩
  exact (uniformDJSourceH1_tested (n := m+1) Ω (Nat.succ_pos m) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi F φ).2

 theorem uniformGreenCover (q : Space (m+1) × Space (m+1))
    (hq : q ∈ regularOffDiagonal (Ω : Set (Space (m+1)))) :
    ∃ r : PhysicalKernelRectangle Ω p γ a I (Ω : Set (Space (m+1))), q.1 ∈ r.V ∧ q.2 ∈ r.U :=
  exists_physical_kernel_rectangle_at (m := m) Ω p γ a I Ω Ω.isOpen (subset_refl _)
    c C N hp hc hC hN hγ ha hlo hhi
    (fun z hz => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo z hz))) hahi
    (fun F ψ _ => uniformDJSourceH1_smoothTest Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi F ψ)
    (uniformDJSourceH1_value_symmetry (n := m+1) Ω (Nat.succ_pos m) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi) q.1 q.2 hq.1 hq.2.1 hq.2.2

local notation "cover" => uniformGreenCover Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi

 def uniformGreenKernel : Space (m+1) × Space (m+1) → ℝ :=
  physicalPatchedKernel (m := m) Ω p γ a I Ω cover
local notation "G" => uniformGreenKernel Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi

 theorem uniformGreenKernel_smooth : ContDiffOn ℝ (⊤ : ℕ∞) G (regularOffDiagonal (Ω : Set (Space (m+1)))) :=
  physicalPatchedKernel_contDiffOn (m := m) Ω p γ a I Ω cover

 theorem uniformGreenKernel_symmetric (x y : Space (m+1)) : G (x,y) = G (y,x) :=
  physicalPatchedKernel_symmetric_all (m := m) Ω p γ a I Ω cover x y

 theorem uniformGreenKernel_diagonal (x : Space (m+1)) : G (x,x) = 0 :=
  physicalPatchedKernel_diagonal (m := m) Ω p γ a I Ω cover x

 theorem uniformGreenKernel_measurable : Measurable G :=
  physicalPatchedKernel_measurable (m := m) Ω p γ a I Ω cover Ω.isOpen

 theorem uniformGreenKernel_nonnegative (q : Space (m+1) × Space (m+1)) : 0 ≤ G q :=
  uniform_physical_patchedKernel_nonnegative (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi S
    (fun F W => (uniformDJSource_weak (n := m+1) Ω (Nat.succ_pos m) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi F W).2) Ω cover q

 theorem uniformGreenKernel_compact_source
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (Space (m+1))))
    (F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))))
    (hF : ∀ᵐ y ∂domainMeasure Ω, y ∉ K → F y = 0)
    (x : Space (m+1)) (hx : x ∈ Ω) (hxK : x ∉ K) :
    ∃ (V : Set (Space (m+1))) (hV : IsOpen V) (hVΩ : V ⊆ (Ω : Set (Space (m+1)))),
      x ∈ V ∧ ∃ f : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
        f =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (wkpBaseCoordinateCLM (restrictCLM hV.measurableSet hVΩ (I F)) : Space (m+1) → ℝ) ∧
        Integrable (fun y => G (x,y) * F y) (domainMeasure Ω) ∧
          (∫ y, G (x,y) * F y ∂domainMeasure Ω) = f x :=
  physicalPatchedKernel_represents_compact_source (m := m) Ω p γ a I Ω cover Ω.isOpen (subset_refl _)
    c C N hp hc hC hN hγ ha hlo hhi
    (fun z hz => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo z hz))) hahi
    (fun F ψ _ => uniformDJSourceH1_smoothTest Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi F ψ)
    (uniformDJSourceH1_value_symmetry (n := m+1) Ω (Nat.succ_pos m) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi) K hK hKΩ F hF x hx hxK

end WeightedCalderon.GreenSource
end

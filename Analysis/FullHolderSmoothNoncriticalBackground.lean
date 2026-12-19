module
public import FullHolderClosedDomainC1Reading
public import CompactSmoothScalarGermAssembly
/-! Constructed Holder readings of every actual smooth scalar near a compact
set, and actual reciprocal / ALL real background powers of a nonvanishing
smooth vector field. No Holder or composition certificate is an input.
Codex AI; actual compact smooth assembly and proved full Holder carrier. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000

theorem exists_holderScalar_of_smooth_near_compact
    {n : ℕ} (K O : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K⊆O)
    (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiffOn ℝ ∞ F O) :
    ∃ f : HolderScalar K a,∀ x : K,holderScalarValue K f x=F x := by
  obtain ⟨V,hV,hKV,hVO,G,hG,hGc,hGs,hEq⟩ :=
    WeightedCalderon.InterfaceGluing.exists_compact_smooth_scalar_extension_of_local_germs
      K O univ hK hO hKO F
      (fun x hx => ⟨O,hO,hKO hx,F,hF,fun _ _ => rfl⟩)
  obtain ⟨f,hf⟩ := exists_holderScalar_of_compact_C1 K a ha0 ha1 G
    (hG.of_le (by simp)) hGc
  refine ⟨f,?_⟩
  intro x
  exact (hf x).trans (hEq ⟨mem_univ _,hKV x.property⟩)

theorem exists_actual_holder_noncritical_background_powers
    {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ ∞ G) (hNonzero : ∀ x∈K,G x≠0) :
    ∃ (g0 : Fin n → HolderScalar K a) (inv0 : HolderScalar K a)
      (powers : ℝ → HolderScalar K a),
      (∀ (i : Fin n) (x : K),holderScalarValue K (g0 i) x=G x i) ∧
      (∀ x : K,0<∑ i : Fin n,(holderScalarValue K (g0 i) x)^2) ∧
      (∀ x : K,holderScalarValue K inv0 x=
        (∑ i : Fin n,(holderScalarValue K (g0 i) x)^2)⁻¹) ∧
      (∀ (b : ℝ) (x : K),holderScalarValue K (powers b) x=
        (∑ i : Fin n,(holderScalarValue K (g0 i) x)^2)^b) := by
  classical
  have hCoords (i : Fin n) := exists_holderScalar_of_smooth_near_compact
    K univ hK isOpen_univ (subset_univ _) a ha0 ha1 (fun x => G x i)
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hG).contDiffOn)
  choose g0 hg0 using hCoords
  let s : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i : Fin n,(G x i)^2
  have hs : ContDiff ℝ ∞ s := by
    apply ContDiff.sum
    intro i hi
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hG).pow 2
  have hPos : ∀ x∈K,0<s x := by
    intro x hx
    have hi : ∃ i : Fin n,G x i≠0 := by
      by_contra h
      push_neg at h
      apply hNonzero x hx
      ext i
      simpa using h i
    obtain ⟨i,hi⟩ := hi
    exact Finset.sum_pos' (fun j hj => sq_nonneg (G x j))
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  let O := {x | 0<s x}
  have hO : IsOpen O := isOpen_lt continuous_const hs.continuous
  have hKO : K⊆O := hPos
  have hPowers (b : ℝ) :
      ∃ f : HolderScalar K a,∀ x : K,holderScalarValue K f x=(s x)^b :=
    exists_holderScalar_of_smooth_near_compact K O hK hO hKO a ha0 ha1
      (fun x => (s x)^b)
      (hs.contDiffOn.rpow_const_of_ne (fun x hx => (show 0<s x from hx).ne'))
  choose powers hPowersRead using hPowers
  refine ⟨g0,powers (-1),powers,hg0,?_,?_,?_⟩
  · intro x
    simpa only [fun i => hg0 i x] using hPos x x.property
  · intro x
    rw [hPowersRead]
    simp only [fun i => hg0 i x,Real.rpow_neg_one]
    rfl
  · intro b x
    rw [hPowersRead]
    simp only [fun i => hg0 i x]
    rfl

end WeightedCalderon.HolderBanach
end

module
public import CompactSymmetricMetricExtension
public import CompactPositiveMetricNeighborhood
public import CompactFlatJetGluing
import Mathlib.Tactic
/-! A genuine common exterior metric on a compact flat boundary patch.
Both original one-sided metrics are retained exactly on one open neighborhood.
ONE ambient smooth extension for each is constructed, and they are equal
throughout the entire common opposite halfspace. One positive width works
for both metrics and for every point of an open neighborhood of the patch.
Input jet equality is the actual full native one-sided Taylor jet equality.
The physical boundary atlas/collar and its Hilbert realization remain separate.
Reuse: pinned BSD-3-Clause OpenAICalderon smooth extension/Taylor gluing;
Mathlib and EllipticPDE Apache-2.0 compact cutoffs/quadratic forms.
New assembly: Codex AI, auxiliary to manuscript Theorem4.2. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter Matrix CalderonN Metric
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_common_ambient_smooth_metric_extensions
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n : ℕ} (K O : Set P) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (A₁ A₂ : P × ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA₁ : ContDiffOn ℝ ∞ A₁ (lowerHalfSpace P))
    (hA₂ : ContDiffOn ℝ ∞ A₂ (lowerHalfSpace P))
    (hSym₁ : ∀ q ∈ lowerHalfSpace P,(A₁ q).IsSymm)
    (hSym₂ : ∀ q ∈ lowerHalfSpace P,(A₂ q).IsSymm)
    (hPos₁ : ∀ p ∈ K,(A₁ (p,0)).PosDef)
    (hPos₂ : ∀ p ∈ K,(A₂ (p,0)).PosDef)
    (hJets : ∀ (k : ℕ) (p : P),p ∈ O →
      iteratedFDerivWithin ℝ k A₁ (lowerHalfSpace P) (p,0) =
        iteratedFDerivWithin ℝ k A₂ (lowerHalfSpace P) (p,0)) :
    ∃ W : Set P,IsOpen W ∧ K ⊆ W ∧ W ⊆ O ∧
      ∃ B₁ B₂ : P × ℝ → Matrix (Fin n) (Fin n) ℝ,
      ContDiff ℝ ∞ B₁ ∧ ContDiff ℝ ∞ B₂ ∧
      (∀ q,(B₁ q).IsSymm) ∧ (∀ q,(B₂ q).IsSymm) ∧
      EqOn B₁ A₁ (W ×ˢ Iic 0) ∧ EqOn B₂ A₂ (W ×ˢ Iic 0) ∧
      EqOn B₁ B₂ (upperJetHalfSpace P) ∧
      ∃ r > 0,∀ p ∈ W,∀ t ∈ closedBall (0 : ℝ) r,
        (B₁ (p,t)).PosDef ∧ (B₂ (p,t)).PosDef := by
  classical
  obtain ⟨W₁,hW₁,hKW₁,B₁,hB₁,hBSym₁,hBA₁,_r,_hr,_hTube⟩ :=
    exists_ambient_smooth_symmetric_metric_extension K hK A₁ hA₁ hSym₁ hPos₁
  let U := W₁ ∩ O
  have hU : IsOpen U := hW₁.inter hO
  have hKU : K ⊆ U := fun p hp => ⟨hKW₁ hp,hKO hp⟩
  obtain ⟨χ,V,hχ,_hχc,hχU,hV,hKV,hVU,hχone,_hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact K U hK hU hKU
  let D (q : P × ℝ) := A₂ q-B₁ q
  have hD : ContDiffOn ℝ ∞ D (lowerHalfSpace P) := by
    simpa only [D,Pi.sub_apply] using! hA₂.sub hB₁.contDiffOn
  have hFlat (k : ℕ) (p : P) (hp : p ∈ U) :
      iteratedFDerivWithin ℝ k D (lowerHalfSpace P) (p,0)=0 := by
    have hWg : {q : P × ℝ | q.1 ∈ W₁} ∈ 𝓝 (p,(0 : ℝ)) :=
      (hW₁.preimage continuous_fst).mem_nhds hp.1
    have hEq : B₁ =ᶠ[𝓝[lowerHalfSpace P] (p,(0 : ℝ))] A₁ := by
      filter_upwards [eventually_mem_nhdsWithin,nhdsWithin_le_nhds hWg]
        with q hqs hqw
      exact hBA₁ ⟨hqw,hqs.2⟩
    have hVal : B₁ (p,0)=A₁ (p,0) := hBA₁ ⟨hp.1,le_rfl⟩
    have hJB := hEq.iteratedFDerivWithin_eq (𝕜 := ℝ) hVal k
    change iteratedFDerivWithin ℝ k (A₂-B₁) (lowerHalfSpace P) (p,0)=0
    rw [iteratedFDerivWithin_sub_apply
      ((hA₂.contDiffWithinAt ⟨mem_univ _,le_rfl⟩).of_le (by simp))
      (hB₁.contDiffWithinAt.of_le (by simp))
      uniqueDiffOn_lowerHalfSpace ⟨mem_univ _,le_rfl⟩,
      hJB,← hJets k p hp.2,sub_self]
  let C := smoothJetJoin (fun q => χ q.1 • D q) (fun _ => 0)
  have hC : ContDiff ℝ ∞ C :=
    contDiff_cutoff_flat_halfspace_join U χ hχ hχU D hD hFlat
  have hZero (p : P) : χ p • D (p,0)=0 := by
    have hz := iteratedFDerivWithin_cutoff_flat_eq_zero U χ hχ hχU D hD hFlat 0 p
    simpa using! congrArg
      (fun L : (P × ℝ) [×0]→L[ℝ] Matrix (Fin n) (Fin n) ℝ => L (fun _ => 0)) hz
  let B₂ (q : P × ℝ) := B₁ q+C q
  have hB₂ : ContDiff ℝ ∞ B₂ := by
    simpa only [B₂,Pi.add_apply] using! hB₁.add hC
  have hCEqLower : EqOn C (fun q => χ q.1 • D q) (lowerHalfSpace P) :=
    smoothJetJoin_eq_lower _ _
  have hCEqUpper : EqOn C (fun _ => 0) (upperJetHalfSpace P) :=
    smoothJetJoin_eq_upper _ _ hZero
  have hBSym₂ (q : P × ℝ) : (B₂ q).IsSymm := by
    apply (hBSym₁ q).add
    by_cases hq : q ∈ lowerHalfSpace P
    · rw [hCEqLower hq]
      exact ((hSym₂ q hq).sub (hBSym₁ q)).smul (χ q.1)
    · have hUpper : q ∈ upperJetHalfSpace P := by
        refine ⟨mem_univ _,le_of_lt ?_⟩
        by_contra hn
        exact hq ⟨mem_univ _,le_of_not_gt hn⟩
      rw [hCEqUpper hUpper]
      exact Matrix.IsSymm.ext (by intro i j; rfl)
  have hBA₂ : EqOn B₂ A₂ (V ×ˢ Iic 0) := by
    intro q hq
    change B₁ q+C q=A₂ q
    rw [hCEqLower ⟨mem_univ _,hq.2⟩]
    change B₁ q+χ q.1 • D q=A₂ q
    rw [hχone hq.1,one_smul]
    dsimp only [D]
    abel
  have hBPos₁ (p : P) (hp : p ∈ K) : (B₁ (p,0)).PosDef := by
    rw [hBA₁ ⟨hKW₁ hp,le_rfl⟩]
    exact hPos₁ p hp
  have hBPos₂ (p : P) (hp : p ∈ K) : (B₂ (p,0)).PosDef := by
    rw [hBA₂ ⟨hKV hp,le_rfl⟩]
    exact hPos₂ p hp
  obtain ⟨P₁,hP₁,hKP₁,r₁,hr₁,hT₁⟩ :=
    exists_open_uniform_positive_metric_tube K hK B₁ hB₁.continuous hBSym₁ hBPos₁
  obtain ⟨P₂,hP₂,hKP₂,r₂,hr₂,hT₂⟩ :=
    exists_open_uniform_positive_metric_tube K hK B₂ hB₂.continuous hBSym₂ hBPos₂
  let W := V ∩ (P₁ ∩ P₂)
  refine ⟨W,hV.inter (hP₁.inter hP₂),
    (fun p hp => ⟨hKV hp,hKP₁ hp,hKP₂ hp⟩),
    (fun p hp => (hVU hp.1).2),B₁,B₂,hB₁,hB₂,hBSym₁,hBSym₂,
    (fun q hq => hBA₁ ⟨(hVU hq.1.1).1,hq.2⟩),
    (fun q hq => hBA₂ ⟨hq.1.1,hq.2⟩),?_,min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  · intro q hq
    change B₁ q=B₁ q+C q
    rw [hCEqUpper hq,add_zero]
  · intro p hp t ht
    exact ⟨hT₁ p hp.2.1 t (closedBall_subset_closedBall (min_le_left _ _) ht),
      hT₂ p hp.2.2 t (closedBall_subset_closedBall (min_le_right _ _) ht)⟩

end WeightedCalderon.InterfaceGluing

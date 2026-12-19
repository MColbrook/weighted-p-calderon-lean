module
public import ActualFiniteTangentialData
public import ActualLocalLinearTangentialBoundaryC1
public import ActualClosedTangentScalarReading
/-! Consequential base of the finite boundary induction. The actual
zeroth data record has genuine H2 and only C1,alpha classical state.
All coefficient/load/unknown first readings and Holder fields needed
for the C1 tangent gain are DERIVED from its actual scalar jets.
The resulting scalar agrees at EVERY closed-face point, by continuity
and native AE uniqueness. Codex AI; attributed native commutator,
actual boundary Campanato and compact jet calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem exists_actual_zeroth_data_tangent_C1
    {O K : Set (EuclideanSpace ℝ (Fin (m+1)))} {a : NNReal}
    (hO : IsOpen O) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hKO : K⊆O) (ha : 0<a) (ha1 : a<1)
    (d : ActualFiniteTangentialData (m+1) 0 O K a)
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P∈HalfSpace.boundary (m+1))
    {R : ℝ} (hR : 0<R) (hBall : nativeClosedUpperBall P (4*R)⊆K)
    (hPos : ∀ x∈K,Matrix.PosDef (fun i j => d.coeff i j x))
    (k : Fin (m+1)) (hk : k≠PDE.Common.lastIndex (n := m+1)) :
    ∃ (s : ℝ) (b C : NNReal) (θ : EuclideanSpace ℝ (Fin (m+1))→ℝ),
      0<s ∧ s≤R/8192 ∧ 0<b ∧ b<1 ∧
      ContDiff ℝ 1 θ ∧ HolderWith C b (fderiv ℝ θ) ∧
      (∀ x∈HalfSpace.boundary (m+1)∩closedBall P s,θ x=0) ∧
      EqOn θ (fun x => gradient d.value x k)
        (closedBall P s∩{x | 0≤x (Fin.last m)}) := by
  classical
  let B := HalfSpace.upper (m+1)∩O
  have hB : IsOpen B := (HalfSpace.isOpen_upper (n := m+1)).inter hO
  let Da := fun i j => PDE.partialDeriv k (d.coeff i j)
  let Df := fun i => PDE.partialDeriv k (d.load i)
  let G := fun j => PDE.partialDeriv j d.value
  obtain ⟨Ca,hDaPair⟩ := exists_actual_finite_family_directional_top_jet_holder
    0 K hK hConv (fun p : Fin (m+1)×Fin (m+1) => d.coeff p.1 p.2)
      (fun p => d.coeff_smooth p.1 p.2)
      (fun _ => EuclideanSpace.single k (1 : ℝ)) d.Ca a ha1.le
      (fun p => d.coeff_holder p.1 p.2)
  have hDa (i j : Fin (m+1)) : HolderOnWith Ca a (Da i j) K := by
    apply (actual_holderOn_iteratedFDeriv_zero_iff _ K Ca a).mp
    simpa only [Da,PDE.partialDeriv] using! (hDaPair (i,j)).2
  obtain ⟨Cf,hDfRaw⟩ := exists_actual_finite_family_directional_top_jet_holder
    0 K hK hConv d.load d.load_smooth
      (fun _ => EuclideanSpace.single k (1 : ℝ)) d.Cf a ha1.le d.load_holder
  have hDf (i : Fin (m+1)) : HolderOnWith Cf a (Df i) K := by
    apply (actual_holderOn_iteratedFDeriv_zero_iff _ K Cf a).mp
    simpa only [Df,PDE.partialDeriv] using! (hDfRaw i).2
  obtain ⟨Cg,hGRaw⟩ := exists_actual_finite_family_directional_top_jet_holder
    0 K hK hConv (fun _ : Fin (m+1) => d.value) (fun _ => d.value_smooth)
      (fun j => EuclideanSpace.single j (1 : ℝ)) d.Cu a ha1.le (fun _ => d.value_holder)
  have hG (j : Fin (m+1)) : HolderOnWith Cg a (G j) K := by
    apply (actual_holderOn_iteratedFDeriv_zero_iff _ K Cg a).mp
    simpa only [G,PDE.partialDeriv] using! (hGRaw j).2
  have hFirstA (i j : Fin (m+1)) :=
    actual_native_first_classical_reading_below_order hB inter_subset_left
      (by omega : 0<1) (le_refl 1) (d.A i j) (d.coeff i j)
        (d.coeff_smooth i j) (d.coeff_reading i j) k
  have hFirstF (i : Fin (m+1)) :=
    actual_native_first_classical_reading_below_order hB inter_subset_left
      (by omega : 0<1) (le_refl 1) (d.F i) (d.load i)
        (d.load_smooth i) (d.load_reading i) k
  have hFirstU (j : Fin (m+1)) :=
    actual_native_first_classical_reading_below_order hB inter_subset_left
      (by omega : 0<1) (by omega : 1≤2) d.U d.value
        d.value_smooth d.value_reading j
  have hKMeasure : domainMeasure (m+1) (HalfSpace.upper (m+1)∩K)≤
      domainMeasure (m+1) B :=
    domainMeasure_le (fun _ hx => ⟨hx.1,hKO hx.2⟩)
  have hEachA (p : Fin (m+1)×Fin (m+1)) : ∃ C : NNReal,
      HolderOnWith C a (d.coeff p.1 p.2) K := by
    obtain ⟨M,C,hM,hC⟩ := exists_actual_Ck_succ_compact_convex_jet_holder_budgets
      0 K hK hConv (d.coeff p.1 p.2) (d.coeff_smooth p.1 p.2) a ha1.le
    exact ⟨C,(actual_holderOn_iteratedFDeriv_zero_iff _ K C a).mp (hC 0 le_rfl)⟩
  choose CA hCA using hEachA
  let CAall := ∑ p,CA p
  have hAHolder (i j : Fin (m+1)) : HolderOnWith CAall a (d.coeff i j) K :=
    (hCA (i,j)).mono_const
      (Finset.single_le_sum (fun p _ => (show (0 : NNReal)≤CA p from zero_le))
        (Finset.mem_univ (i,j)))
  obtain ⟨T,s,b,C,θ,hT,hs,hsR,hb,hb1,hθ,hθH,hFace,hθRead⟩ :=
    exists_actual_local_linear_tangential_boundary_C1 d.A d.F d.U d.trace
      O hO (wkpBaseCoordinateCLM d.f) (fun V _ => d.weak V) k hk
      K hK Da Df G Ca Cf Cg a ha hDa hDf hG
      (fun i j => by simpa only [firstDerivIndex_one] using!
        (hFirstA i j).filter_mono (ae_mono hKMeasure))
      (fun i => by simpa only [firstDerivIndex_one] using!
        (hFirstF i).filter_mono (ae_mono hKMeasure))
      (fun j => by simpa only [wkpCoordinateCLM_apply,lowerOrderCLM_apply,
          DerivIndex.castOrder_singleDerivIndex] using!
        (hFirstU j).filter_mono (ae_mono hKMeasure))
      hKO d.scalar d.Cq
      ((actual_holderOn_iteratedFDeriv_zero_iff _ K d.Cq a).mp d.scalar_holder)
      (d.scalar_reading.filter_mono (ae_mono hKMeasure)) ha1 P hP hR hBall
      d.coeff CAall hAHolder hPos
      (fun i j => (d.coeff_reading i j).filter_mono (ae_mono hKMeasure))
  have hSmall : HalfSpace.upper (m+1)∩ball P s⊆B := by
    intro x hx
    refine ⟨hx.1,hKO (hBall ?_)⟩
    constructor
    · have hu : 0<x (PDE.Common.lastIndex (n := m+1)) := hx.1
      exact hu.le
    · have hd : dist x P<s := hx.2
      change dist x P<4*R
      linarith
  have hPart : (wkpBaseCoordinateCLM (partialDerivCLM k d.U) : EuclideanSpace ℝ (Fin (m+1))→ℝ)
      =ᵐ[domainMeasure (m+1) B] G k := by
    simpa only [partialDerivCLM,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,
      derivativeWordCLM_apply,derivativeWordIndex_singleton_baseIndex] using! hFirstU k
  have hAE : θ=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P s)]
      PDE.partialDeriv k d.value :=
    hθRead.trans (hPart.filter_mono (ae_mono (domainMeasure_le hSmall)))
  have hPoint := actual_tangent_scalar_eq_on_closed_halfball_of_ae
    P hs (show s/2<s by linarith) d.value θ d.value_smooth hθ.continuous k hAE
  refine ⟨s/2,b,C,θ,by positivity,by linarith,hb,hb1,hθ,hθH,?_,hPoint⟩
  intro x hx
  exact hFace x ⟨hx.1,by
    change dist x P≤ s
    have hd : dist x P≤ s/2 := hx.2
    linarith⟩

end WeightedCalderon.CriticalRegularity

module
public import production_contract_full.EnergySobolevVocabulary
public import FullPaperSobolevSourceBridge
public import FullPaperWeakDNSourceBridge
public import PhysicalHilbertTrace
/-! All rough zero-boundary H1 graphs, with exact native conversion.
Weak-gradient and simultaneous compact-test closure properties are derived,
not assumed. Codex AI; actual graph and zero-trace
characterizations in the attributed PDEAtlas/source bridges are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem memW1p_congr_gradient_ae {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    {p : ℝ} {u : Space n → ℝ} {g h : Space n → Space n}
    (hu : MemW1p Ω p u g) (hgh : g =ᵐ[domainMeasure Ω] h) :
    MemW1p Ω p u h := by
  refine ⟨hu.value_memLp,(memLp_congr_ae hgh).mp hu.gradient_memLp,?_⟩
  intro φ v
  obtain ⟨hiu,hig,he⟩ := hu.weakGradient φ v
  have hEq : (fun x => ⟪h x,v⟫_ℝ * φ x) =ᵐ[domainMeasure Ω]
      fun x => ⟪g x,v⟫_ℝ * φ x :=
    hgh.symm.mono (fun x hx => congrArg (fun z => ⟪z,v⟫_ℝ * φ x) hx)
  exact ⟨hiu,hig.congr hEq.symm,
    he.trans (congrArg (fun z : ℝ => -z) (integral_congr_ae hEq.symm))⟩

theorem hasZeroTrace_congr_gradient_ae {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ} {u : Space n → ℝ}
    {g h : Space n → Space n} (hgh : g =ᵐ[domainMeasure Ω] h)
    (hu : HasZeroTrace Ω p u g) : HasZeroTrace Ω p u h := by
  obtain ⟨φ,hv,hg⟩ := hu
  refine ⟨φ,hv,?_⟩
  have hNorm (k : ℕ) :
      eLpNorm (fun x => gradient (φ k : Space n → ℝ) x-h x)
        (ENNReal.ofReal p) (domainMeasure Ω) =
      eLpNorm (fun x => gradient (φ k : Space n → ℝ) x-g x)
        (ENNReal.ofReal p) (domainMeasure Ω) :=
    eLpNorm_congr_ae (hgh.symm.mono
      (fun x hx => congrArg (fun z => gradient (φ k : Space n → ℝ) x-z) hx))
  simpa only [hNorm] using hg

theorem hasZeroTrace_gradient_ae_iff {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ} {u : Space n → ℝ}
    {g h : Space n → Space n} (hgh : g =ᵐ[domainMeasure Ω] h) :
    HasZeroTrace Ω p u g ↔ HasZeroTrace Ω p u h :=
  ⟨hasZeroTrace_congr_gradient_ae hgh,hasZeroTrace_congr_gradient_ae hgh.symm⟩

theorem native_exponentCast_base_eq {n k : ℕ} (Ω : Set (Space n))
    {P Q : ENNReal} [Fact (1 ≤ P)] [Fact (1 ≤ Q)] (hPQ : P=Q)
    (U : WkpSpaceOn n k P Ω) :
    (wkpBaseCoordinateCLM (WeakProblem.sobolevExponentCast Ω hPQ U) : Space n → ℝ) =
      (wkpBaseCoordinateCLM U : Space n → ℝ) := by
  subst Q
  rfl

theorem native_exponentCast_gradient_eq {n : ℕ} (Ω : Set (Space n))
    {P Q : ENNReal} [Fact (1 ≤ P)] [Fact (1 ≤ Q)] (hPQ : P=Q)
    (U : WkpSpaceOn n 1 P Ω) :
    (wkpGradientCLM (WeakProblem.sobolevExponentCast Ω hPQ U) : Space n → Space n) =
      (wkpGradientCLM U : Space n → Space n) := by
  subst Q
  rfl

theorem native_exponentCast_mem_zero_iff {n k : ℕ} (Ω : Set (Space n))
    {P Q : ENNReal} [Fact (1 ≤ P)] [Fact (1 ≤ Q)] (hPQ : P=Q)
    (U : WkpSpaceOn n k P Ω) :
    WeakProblem.sobolevExponentCast Ω hPQ U ∈
        (wkp0SubmoduleOn (n := n) (k := k) (p := Q) (Ω := Ω)).toSubmodule ↔
      U∈(wkp0SubmoduleOn (n := n) (k := k) (p := P) (Ω := Ω)).toSubmodule := by
  subst Q
  rfl

theorem h1Gradient_eq_native_ae {n : ℕ} {Ω : Set (Space n)} (U : Hk n 1 Ω) :
    h1Gradient U =ᵐ[volume.restrict Ω] (wkpGradientCLM (toNativeHk U) : Space n → Space n) := by
  filter_upwards [wkpGradientCLM_apply_ae (toNativeHk U)] with x hx
  ext i
  exact (hx i).symm

private theorem real_h1_cast_readings {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (U : Hk n 1 (Ω : Set (Space n))) :
    let N := WeakProblem.sobolevExponentCast (Ω : Set (Space n))
      (by norm_num : (2 : ENNReal)=ENNReal.ofReal (2 : ℝ)) (toNativeHk U)
    WeakProblem.atlasValue N=hkBase U ∧
      WeakProblem.atlasGradient N =ᵐ[domainMeasure Ω] h1Gradient U := by
  dsimp only
  constructor
  · exact native_exponentCast_base_eq _ _ _
  · change (wkpGradientCLM (WeakProblem.sobolevExponentCast _ _ _) : Space n → Space n)
      =ᵐ[domainMeasure Ω] h1Gradient U
    rw [native_exponentCast_gradient_eq]
    exact (h1Gradient_eq_native_ae U).symm

theorem h1_memW1p {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (U : Hk n 1 (Ω : Set (Space n))) : MemW1p Ω 2 (hkBase U) (h1Gradient U) := by
  let N := WeakProblem.sobolevExponentCast (Ω : Set (Space n))
    (by norm_num : (2 : ENNReal)=ENNReal.ofReal (2 : ℝ)) (toNativeHk U)
  have hM := (memW1p_iff_source Ω 2 _ _).mpr (WeakProblem.atlasSobolev_memW1p N)
  obtain ⟨hBase,hGrad⟩ := real_h1_cast_readings Ω U
  rw [hBase] at hM
  exact memW1p_congr_gradient_ae hM hGrad

theorem h01_condition_iff_native {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (U : Hk n 1 (Ω : Set (Space n))) :
    HasZeroTrace Ω 2 (hkBase U) (h1Gradient U) ↔
      toNativeHk U∈(wkp0SubmoduleOn (n := n) (k := 1) (p := (2 : ENNReal))
        (Ω := (Ω : Set (Space n)))).toSubmodule := by
  let N := WeakProblem.sobolevExponentCast (Ω : Set (Space n))
    (by norm_num : (2 : ENNReal)=ENNReal.ofReal (2 : ℝ)) (toNativeHk U)
  obtain ⟨hBase,hGrad⟩ := real_h1_cast_readings Ω U
  have hz := WeakProblem.hasZeroTrace_iff_atlasW0 (WeakProblem.atlasSobolev_memW1p N)
  rw [WeakProblem.atlasSobolev_roundTrip] at hz
  have hRead : HasZeroTrace Ω 2 (hkBase U) (h1Gradient U) ↔
      WeakProblem.HasZeroTrace Ω 2 (WeakProblem.atlasValue N) (WeakProblem.atlasGradient N) := by
    rw [hBase]
    exact (hasZeroTrace_gradient_ae_iff hGrad).symm
  exact (hRead.trans hz).trans (native_exponentCast_mem_zero_iff _ _ _)

def toNativeH01 {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)} (U : H01 Ω) :
    Wkp0SpaceOn n 1 (2 : ENNReal) (Ω : Set (Space n)) :=
  ⟨toNativeHk U.val,(h01_condition_iff_native Ω U.val).mp U.property⟩

def ofNativeH01 {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    (U : Wkp0SpaceOn n 1 (2 : ENNReal) (Ω : Set (Space n))) : H01 Ω :=
  ⟨ofNativeHk U.val,(h01_condition_iff_native Ω (ofNativeHk U.val)).mpr U.property⟩

theorem ofNative_toNative_H01 {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    (U : H01 Ω) : ofNativeH01 (toNativeH01 U)=U := by
  apply Subtype.ext
  exact ofNative_toNative_Hk U.val

theorem toNative_ofNative_H01 {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    (U : Wkp0SpaceOn n 1 (2 : ENNReal) (Ω : Set (Space n))) :
    toNativeH01 (ofNativeH01 U)=U := by
  apply Subtype.ext
  exact toNative_ofNative_Hk U.val

theorem h01Norm_eq_native {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    (U : H01 Ω) : h01Norm U=‖toNativeH01 U‖ := rfl

theorem h01Base_eq_native {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    (U : H01 Ω) :
    h01Base U=(wkpBaseCoordinateCLM (toNativeH01 U : WkpSpaceOn n 1 2 (Ω : Set (Space n))) :
      Space n → ℝ) := rfl

end PalomarPaper
end

import KnotHolonomy.ProofExecution20261021.SourceNFScalarReadbackV2
import KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarScalarExtension
import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalExponentialCalculus
import KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 200000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family
open KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotComplement KnotExterior
open KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Dots.Development
open SphereIntegration ManifoldConnections GaugeGeometry ReferenceConnection FlatCorrespondence
open SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.ProofExecution20261021
open SourceMarkedFamilyAlignment SourceNativeNormalAngle SourceNativeClockLog SourceClockBetaPrimitive
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
namespace KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalCollarGaugeNormalization.LAST.txt" "G0:01:PREFIX_SYNC_200K_NOT_PASS")
  Lean.logInfo "G0:01:PREFIX_SYNC_200K_NOT_PASS"

abbrev CircleForm := (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ

def BetaSmooth (beta : CircleForm) : Prop :=
  ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
    (fun v : TangentBundle (𝓡 1) Circle => beta v.proj v.2)

def sourceRadius (m : ℕ) (hm : 2 ≤ m) : ℝ := SourceNFScalarReadbackV2.sourceNFRadius m hm
def r0 (m : ℕ) (hm : 2 ≤ m) : ℝ := sourceRadius m hm / 16
def r1 (m : ℕ) (hm : 2 ≤ m) : ℝ := sourceRadius m hm / 8
def r2 (m : ℕ) (hm : 2 ≤ m) : ℝ := sourceRadius m hm / 4

def radialScale (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  8 * outerRadius (sourceRepresentative m) / sourceRadius m hm

def cutoff (m : ℕ) (hm : 2 ≤ m) (z : E2) : ℝ :=
  radialCutoff (sourceRepresentative m) (radialScale m hm • z)

theorem radius_spec (m : ℕ) (hm : 2 ≤ m) :
    0 < r0 m hm ∧ r0 m hm < r1 m hm ∧ r1 m hm < r2 m hm ∧
    r2 m hm < sourceRadius m hm ∧ sourceRadius m hm ≤ tubeRadius (sourceRepresentative m) := by
  have h := SourceNFScalarReadbackV2.sourceNFRadius_spec m hm
  dsimp [r0, r1, r2, sourceRadius]
  exact ⟨by linarith [h.1], by linarith [h.1], by linarith [h.1], by linarith [h.1], h.2.1⟩

private theorem scale_pos (m : ℕ) (hm : 2 ≤ m) : 0 < radialScale m hm := by
  exact div_pos (mul_pos (by norm_num) (outerRadius_pos _))
    (SourceNFScalarReadbackV2.sourceNFRadius_spec m hm).1

private theorem scale_inner (m : ℕ) (hm : 2 ≤ m) :
    radialScale m hm * r0 m hm = innerRadius (sourceRepresentative m) := by
  have hR := ne_of_gt (SourceNFScalarReadbackV2.sourceNFRadius_spec m hm).1
  dsimp [radialScale, r0, sourceRadius, innerRadius, outerRadius]
  field_simp
  ring

private theorem scale_outer (m : ℕ) (hm : 2 ≤ m) :
    radialScale m hm * r1 m hm = outerRadius (sourceRepresentative m) := by
  have hR := ne_of_gt (SourceNFScalarReadbackV2.sourceNFRadius_spec m hm).1
  dsimp [radialScale, r1, sourceRadius]
  field_simp

theorem cutoff_spec (m : ℕ) (hm : 2 ≤ m) :
    ContDiff ℝ ∞ (cutoff m hm) ∧
    (∀ z : E2, ‖z‖ ≤ r0 m hm → cutoff m hm z = 1) ∧
    (∀ z : E2, r1 m hm ≤ ‖z‖ → cutoff m hm z = 0) := by
  refine ⟨(radialCutoff_contDiff _).comp (by fun_prop), ?_, ?_⟩
  · intro z hz
    apply radialCutoff_eq_one
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos m hm)]
    rw [← scale_inner m hm]
    exact mul_le_mul_of_nonneg_left hz (scale_pos m hm).le
  · intro z hz
    apply radialCutoff_eq_zero
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos m hm), ← scale_outer m hm]
    exact mul_le_mul_of_nonneg_left hz (scale_pos m hm).le

def extensionDomain (m : ℕ) (hm : 2 ≤ m) : Set (Complement (sourceRepresentative m)) :=
  puncturedTube (sourceRepresentative m) ∩
    {p | ‖(tubeInverse (sourceRepresentative m) p).2‖ < r2 m hm}

def extensionRegion (m : ℕ) (hm : 2 ≤ m) : Set (Complement (sourceRepresentative m)) :=
  ((↑) : Complement (sourceRepresentative m) → S3) ⁻¹'
    (tubeMap (sourceRepresentative m) '' closedRadialDomain (r1 m hm))

def sourceCorrection (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) (p : Source) : ℝ :=
  omega * normalAngle m hm p - betaClockPrimitive m hm beta p

def globalCorrection (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm)
    (p : Complement (sourceRepresentative m)) : ℝ := by
  classical
  exact if p ∈ extensionDomain m hm then
    cutoff m hm (tubeInverse (sourceRepresentative m) p).2 *
      sourceCorrection m hm omega beta (tubeInverse (sourceRepresentative m) p) else 0

private theorem extensionDomain_open (m : ℕ) (hm : 2 ≤ m) : IsOpen (extensionDomain m hm) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hi := (tubeInverse_contMDiffAt _ hx.1).continuousAt.snd.norm
  exact Filter.inter_mem ((puncturedTube_isOpen _).mem_nhds hx.1)
    (hi.eventually_lt continuousAt_const hx.2)

private theorem extensionRegion_closed (m : ℕ) (hm : 2 ≤ m) : IsClosed (extensionRegion m hm) :=
  (((closedRadialDomain_isCompact (r1 m hm)).image
    (tubeMap_contMDiff (sourceRepresentative m)).continuous).isClosed).preimage continuous_subtype_val

private theorem extensionRegion_subset (m : ℕ) (hm : 2 ≤ m) :
    extensionRegion m hm ⊆ extensionDomain m hm := by
  rintro x ⟨y, hy, he⟩
  have hr := radius_spec m hm
  have hyt : y ∈ (tubeDomainOpen (sourceRepresentative m) : Set Source) :=
    hy.trans_lt ((hr.2.2.1.trans hr.2.2.2.1).trans_le hr.2.2.2.2)
  have ht : x ∈ puncturedTube (sourceRepresentative m) := by
    change (x : S3) ∈ (tubeImageOpen (sourceRepresentative m) : Set S3)
    rw [← he]
    exact (tubularHomeomorph _).map_source hyt
  have hi : tubeInverse (sourceRepresentative m) x = y := by
    change (tubularHomeomorph (sourceRepresentative m)).symm (x : S3) = y
    rw [← he]
    exact (tubularHomeomorph _).left_inv hyt
  refine ⟨ht, ?_⟩
  change ‖(tubeInverse (sourceRepresentative m) x).2‖ < r2 m hm
  rw [hi]
  exact hy.trans_lt hr.2.2.1

private theorem globalCorrection_zero (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm)
    (p : Complement (sourceRepresentative m)) (hp : p ∉ extensionRegion m hm) :
    globalCorrection m hm omega beta p = 0 := by
  classical
  by_cases hd : p ∈ extensionDomain m hm
  · rw [globalCorrection, if_pos hd]
    have hz : r1 m hm ≤ ‖(tubeInverse (sourceRepresentative m) p).2‖ := by
      by_contra h
      exact hp ⟨tubeInverse _ p, (lt_of_not_ge h).le, tubeInverse_right_inv _ hd.1⟩
    rw [(cutoff_spec m hm).2.2 _ hz, zero_mul]
  · simp only [globalCorrection, hd, ↓reduceIte]

private theorem sourceCorrection_smooth_at (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (beta : CircleForm) (hb : BetaSmooth beta) (p : Source)
    (hn : p.2 ≠ 0) (hr : ‖p.2‖ < r2 m hm) :
    ContMDiffAt sourceModel 𝓘(ℝ, ℝ) ∞ (sourceCorrection m hm omega beta) p := by
  have hR := SourceNFScalarReadbackV2.sourceNFRadius_spec m hm
  have hlt : ‖p.2‖ < sourceRadius m hm := hr.trans (radius_spec m hm).2.2.2.1
  have ha : p ∈ angleSourceOpen m hm := ⟨norm_pos_iff.mpr hn, hlt.trans_le hR.2.2.1⟩
  have hc : p ∈ clockSourceOpen m hm := hlt.trans_le hR.2.2.2.1
  have hu := (normalAngle_contMDiffOn m hm p ha).contMDiffAt ((angleSourceOpen m hm).isOpen.mem_nhds ha)
  have hp := ((betaClockPrimitive_spatial_spec m hm beta hb).2.1 p hc).contMDiffAt
    ((clockSourceOpen m hm).isOpen.mem_nhds hc)
  exact ((contMDiffAt_const (c := omega)).mul hu).sub hp

theorem globalCorrection_contMDiff (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (beta : CircleForm) (hb : BetaSmooth beta) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (globalCorrection m hm omega beta) := by
  intro x
  classical
  by_cases hx : x ∈ extensionDomain m hm
  · have hi := tubeInverse_contMDiffAt _ hx.1
    have hq := (sourceCorrection_smooth_at m hm omega beta hb (tubeInverse _ x)
      (tubeInverse_normal_ne_zero _ hx.1) hx.2).comp x hi
    have he := (cutoff_spec m hm).1.contDiffAt.contMDiffAt.comp x (contMDiffAt_snd.comp x hi)
    apply (he.mul hq).congr_of_eventuallyEq
    filter_upwards [(extensionDomain_open m hm).mem_nhds hx] with y hy
    simp only [globalCorrection, hy, ↓reduceIte]
    rfl
  · have hc : x ∉ extensionRegion m hm := fun h => hx (extensionRegion_subset m hm h)
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(extensionRegion_closed m hm).isOpen_compl.mem_nhds hc] with y hy
    exact globalCorrection_zero m hm omega beta y hy

theorem nativeCorrection_near (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < r0 m hm) :
    globalCorrection m hm omega beta (nativeTubeParam (sourceRepresentative m) x) =
      SourceNFScalarReadbackV2.correctionNative m hm omega beta x := by
  have hi := tubeInverse_nativeTubeParam (sourceRepresentative m) x
  have hr := radius_spec m hm
  have hd : nativeTubeParam (sourceRepresentative m) x ∈ extensionDomain m hm := by
    refine ⟨nativeTubeParam_mem_puncturedTube _ x, ?_⟩
    change ‖(tubeInverse (sourceRepresentative m) (nativeTubeParam (sourceRepresentative m) x)).2‖ < r2 m hm
    rw [hi]
    exact hx.trans (hr.2.1.trans hr.2.2.1)
  classical
  rw [globalCorrection, if_pos hd, hi, (cutoff_spec m hm).2.1 _ hx.le, one_mul]
  rfl

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalCollarGaugeNormalization.LAST.txt" "G0:02:ACTUAL_EXTENSION_PREFIX_EOF_NOT_PASS")
  Lean.logInfo "G0:02:ACTUAL_EXTENSION_PREFIX_EOF_NOT_PASS"
set_option maxHeartbeats 2400000

private theorem nativeCorrection_germ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < r0 m hm) :
    (fun y : nativeTubeSourceOpen (sourceRepresentative m) =>
      globalCorrection m hm omega beta (nativeTubeParam (sourceRepresentative m) y)) =ᶠ[𝓝 x]
        SourceNFScalarReadbackV2.correctionNative m hm omega beta := by
  have ho : IsOpen {y : nativeTubeSourceOpen (sourceRepresentative m) | ‖y.val.2‖ < r0 m hm} :=
    isOpen_lt (continuous_snd.comp continuous_subtype_val).norm continuous_const
  filter_upwards [ho.mem_nhds hx] with y hy
  exact nativeCorrection_near m hm omega beta y hy

private theorem real_mvfderiv_germ
    {K : Representative} {f g : nativeTubeSourceOpen K → ℝ}
    {x : nativeTubeSourceOpen K} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv sourceModel f x = mvfderiv sourceModel g x := by
  have hx : f x = g x :=
    (show x ∈ {y : nativeTubeSourceOpen K | f y = g y} from mem_of_mem_nhds h)
  have hd : mfderiv sourceModel 𝓘(ℝ, ℝ) f x = mfderiv sourceModel 𝓘(ℝ, ℝ) g x := by
    apply ContinuousLinearMap.ext
    intro u
    have hu := congrArg
      (fun L : TangentSpace sourceModel x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (f x) => L u)
      (h.mfderiv_eq (I := sourceModel) (I' := 𝓘(ℝ, ℝ)))
    change mfderiv sourceModel 𝓘(ℝ, ℝ) f x u = mfderiv sourceModel 𝓘(ℝ, ℝ) g x u at hu
    exact hu
  unfold mvfderiv
  rw [hd, hx]

theorem nativeCorrection_derivative_near (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (beta : CircleForm) (hb : BetaSmooth beta)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < r0 m hm)
    (u : TangentSpace sourceModel x) :
    mvfderiv (𝓡 3) (globalCorrection m hm omega beta) (nativeTubeParam (sourceRepresentative m) x)
        (mfderiv sourceModel (𝓡 3) (nativeTubeParam (sourceRepresentative m)) x u) =
      mvfderiv sourceModel (SourceNFScalarReadbackV2.correctionNative m hm omega beta) x u := by
  have hc := mvfderiv_comp_apply x
    ((globalCorrection_contMDiff m hm omega beta hb).mdifferentiable (by simp) _)
    ((nativeTubeParam_contMDiff (sourceRepresentative m)).mdifferentiable (by simp) x) u
  have he := congrArg (fun L => L u) (real_mvfderiv_germ (nativeCorrection_germ m hm omega beta x hx))
  exact hc.symm.trans he

def gaugeFunction (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm)
    (p : Complement (sourceRepresentative m)) : SU2 :=
  SU2Characters.meridian (globalCorrection m hm omega beta p)

theorem gaugeFunction_contMDiff (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (beta : CircleForm) (hb : BetaSmooth beta) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun p => (gaugeFunction m hm omega beta p : Matrix2)) :=
  meridianMatrix_contDiff.contMDiff.comp (globalCorrection_contMDiff m hm omega beta hb)

def smoothGauge (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) (hb : BetaSmooth beta) :
    KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (sourceRepresentative m) :=
  ⟨gaugeFunction m hm omega beta, gaugeFunction_contMDiff m hm omega beta hb⟩

def normalize (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) (hb : BetaSmooth beta)
    (A : ChernSimonsFunctional.SmoothForm (sourceRepresentative m)) :
    ChernSimonsFunctional.SmoothForm (sourceRepresentative m) where
  form := manifoldGaugeTransform (𝓡 3) A.form (gaugeFunction m hm omega beta)
  mem_su2 := fun p u => manifoldGaugeTransform_mem_su2 (𝓡 3) A.form _ p u
    (A.mem_su2 p u) ((gaugeFunction_contMDiff m hm omega beta hb).mdifferentiable (by simp) p)
  smooth := manifoldGaugeTransform_contMDiff (𝓡 3) A.form _ A.smooth
    (gaugeFunction_contMDiff m hm omega beta hb)

def sourceBeta (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) (s : Circle) :
    TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
  omega • phaseMaurer m hm s -
    (beta (TwoBoxSourceClock.sourceDiffeomorph m s)).comp
      (mfderiv (𝓡 1) (𝓡 1) (TwoBoxSourceClock.sourceDiffeomorph m) s)

theorem sourceBeta_contMDiff (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (beta : CircleForm) (hb : BetaSmooth beta) :
    BetaSmooth (sourceBeta m hm omega beta) := by
  unfold BetaSmooth at hb ⊢
  have htm := (TwoBoxSourceClock.sourceDiffeomorph m).contMDiff.contMDiff_tangentMap
    (m := ∞) (by simp)
  have hpb := hb.comp htm
  have hout := ((contMDiff_const (c := omega)).mul (phaseMaurer_contMDiff m hm)).sub hpb
  apply hout.congr
  intro z
  rfl

def sourceBasepoint (m : ℕ) : Complement (sourceRepresentative m) :=
  KnotExterior.exteriorInclusion (sourceRepresentative m) (KnotExterior.boundaryPoint (sourceRepresentative m))

theorem gauge_based (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) :
    gaugeFunction m hm omega beta (SourceCanonicalHolonomyReadback.sourceBasepoint m) = 1 := by
  change gaugeFunction m hm omega beta (sourceBasepoint m) = 1
  have hb : sourceBasepoint m ∉ puncturedTube (sourceRepresentative m) := by
    exact (KnotExterior.boundaryPoint (sourceRepresentative m)).property
  have hd : sourceBasepoint m ∉ extensionDomain m hm := fun h => hb h.1
  classical
  simp only [gaugeFunction, globalCorrection, hd, ↓reduceIte, meridian_zero]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalCollarGaugeNormalization.LAST.txt" "G0:03:ACTUAL_SU2_ACTION_NOT_PASS")
  Lean.logInfo "G0:03:ACTUAL_SU2_ACTION_NOT_PASS"

private theorem meridian_H_commute (q : ℝ) :
    (SU2Characters.meridian q : Matrix2) * KnotHolonomy.Analysis.SU2AngularConnection.H =
      KnotHolonomy.Analysis.SU2AngularConnection.H * (SU2Characters.meridian q : Matrix2) := by
  rw [SU2Characters.meridian_coe, SU2Characters.meridianMatrix_exponential]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KnotHolonomy.Analysis.SU2AngularConnection.H, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem meridian_H_conjugate (q c : ℝ) :
    (SU2Characters.meridian q : Matrix2) * (c • KnotHolonomy.Analysis.SU2AngularConnection.H) *
      ((SU2Characters.meridian q)⁻¹ : SU2) = c • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  have hi : (SU2Characters.meridian q : Matrix2) * ((SU2Characters.meridian q)⁻¹ : SU2) = 1 := by
    change ((SU2Characters.meridian q * (SU2Characters.meridian q)⁻¹ : SU2) : Matrix2) = 1
    simp
  calc
    _ = c • (((SU2Characters.meridian q : Matrix2) * KnotHolonomy.Analysis.SU2AngularConnection.H) *
        ((SU2Characters.meridian q)⁻¹ : SU2)) := by simp only [mul_smul_comm, smul_mul_assoc]
    _ = c • KnotHolonomy.Analysis.SU2AngularConnection.H := by
      rw [meridian_H_commute, mul_assoc, hi, mul_one]

private theorem gauge_log_derivative_near (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (beta : CircleForm) (hb : BetaSmooth beta)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < r0 m hm)
    (u : TangentSpace sourceModel x) :
    mvfderiv (𝓡 3) (fun p => (gaugeFunction m hm omega beta p : Matrix2))
        (nativeTubeParam (sourceRepresentative m) x)
        (mfderiv sourceModel (𝓡 3) (nativeTubeParam (sourceRepresentative m)) x u) *
      ((gaugeFunction m hm omega beta (nativeTubeParam (sourceRepresentative m) x))⁻¹ : SU2) =
    mvfderiv sourceModel (SourceNFScalarReadbackV2.correctionNative m hm omega beta) x u •
      KnotHolonomy.Analysis.SU2AngularConnection.H := by
  have hd := meridianMatrix_mvfderiv (𝓡 3)
    ((globalCorrection_contMDiff m hm omega beta hb).mdifferentiable (by simp)
      (nativeTubeParam (sourceRepresentative m) x))
    (mfderiv sourceModel (𝓡 3) (nativeTubeParam (sourceRepresentative m)) x u)
  change mvfderiv (𝓡 3) (fun p => (SU2Characters.meridian (globalCorrection m hm omega beta p) : Matrix2)) _ _ * _ = _
  rw [hd, nativeCorrection_derivative_near m hm omega beta hb x hx u, smul_mul_assoc, mul_assoc]
  have hi : (gaugeFunction m hm omega beta (nativeTubeParam (sourceRepresentative m) x) : Matrix2) *
      ((gaugeFunction m hm omega beta (nativeTubeParam (sourceRepresentative m) x))⁻¹ : SU2) = 1 := by
    change ((gaugeFunction m hm omega beta (nativeTubeParam (sourceRepresentative m) x) *
      (gaugeFunction m hm omega beta (nativeTubeParam (sourceRepresentative m) x))⁻¹ : SU2) : Matrix2) = 1
    simp
  dsimp only [gaugeFunction] at hi ⊢
  rw [hi, mul_one]

private theorem source_clock_chain (m : ℕ) (p : Source) (v : TangentSpace sourceModel p) :
    mfderiv sourceModel (𝓡 1) (fun q : Source => TwoBoxSourceClock.sourceDiffeomorph m q.1) p v =
      mfderiv (𝓡 1) (𝓡 1) (TwoBoxSourceClock.sourceDiffeomorph m) p.1 v.1 := by
  have hc := mfderiv_comp_apply (I := sourceModel) (I' := 𝓡 1) (I'' := 𝓡 1) p
    ((TwoBoxSourceClock.sourceDiffeomorph m).contMDiff.mdifferentiable (by simp) p.1)
    mdifferentiableAt_fst v
  simp only [Function.comp_def, mfderiv_fst] at hc
  change mfderiv sourceModel (𝓡 1) (fun q : Source => TwoBoxSourceClock.sourceDiffeomorph m q.1) p v =
    mfderiv (𝓡 1) (𝓡 1) (TwoBoxSourceClock.sourceDiffeomorph m) p.1 v.1 at hc
  exact hc

private theorem normalized_native_from_scalar (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (beta : CircleForm) (hb : BetaSmooth beta)
    (A : ChernSimonsFunctional.SmoothForm (sourceRepresentative m))
    (hscalar : ∀ (x : nativeTubeSourceOpen (sourceRepresentative m)),
      ‖x.val.2‖ < SourceNFScalarReadbackV2.sourceNFRadius m hm → ∀ u : TangentSpace sourceModel x,
      nativeTubeMatrixPullback (sourceRepresentative m) A.form x u =
        SourceNFScalarReadbackV2.residualScalar m hm omega beta x u • KnotHolonomy.Analysis.SU2AngularConnection.H +
        mvfderiv sourceModel (SourceNFScalarReadbackV2.correctionNative m hm omega beta) x u • KnotHolonomy.Analysis.SU2AngularConnection.H) :
    NativeCollarNormalForm (sourceRepresentative m) (normalize m hm omega beta hb A).form omega
      (sourceBeta m hm omega beta) (r0 m hm) := by
  intro x hx u
  have hr := radius_spec m hm
  have hxR : ‖x.val.2‖ < SourceNFScalarReadbackV2.sourceNFRadius m hm :=
    hx.trans ((hr.2.1.trans hr.2.2.1).trans hr.2.2.2.1)
  have hA := hscalar x hxR u
  have hlog := gauge_log_derivative_near m hm omega beta hb x hx u
  change (gaugeFunction m hm omega beta (nativeTubeParam (sourceRepresentative m) x) : Matrix2) *
      nativeTubeMatrixPullback (sourceRepresentative m) A.form x u *
      ((gaugeFunction m hm omega beta (nativeTubeParam (sourceRepresentative m) x))⁻¹ : SU2) -
    mvfderiv (𝓡 3) (fun p => (gaugeFunction m hm omega beta p : Matrix2))
      (nativeTubeParam (sourceRepresentative m) x)
      (mfderiv sourceModel (𝓡 3) (nativeTubeParam (sourceRepresentative m)) x u) *
      ((gaugeFunction m hm omega beta (nativeTubeParam (sourceRepresentative m) x))⁻¹ : SU2) = _
  rw [hA, ← add_smul, hlog]
  dsimp only [gaugeFunction]
  rw [meridian_H_conjugate, add_smul, add_sub_cancel_right]
  simp only [SourceNFScalarReadbackV2.residualScalar, sourceBeta,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  rw [source_clock_chain m (x : Source) (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u)]
  rw [← add_smul]
  apply congrArg (fun c : ℝ => c • KnotHolonomy.Analysis.SU2AngularConnection.H)
  simp only [smul_eq_mul]
  ring

private theorem reference_beta_smooth (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    BetaSmooth (targetReferenceBeta m hm omega) :=
  (targetReferenceBeta_joint_contMDiff m hm).comp (contMDiff_id.prodMk contMDiff_const)

private theorem full_beta_smooth (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    BetaSmooth (targetFullNativeBeta m hm t) :=
  (targetFullNativeBeta_joint_contMDiff m hm).comp (contMDiff_id.prodMk contMDiff_const)

private theorem residue_beta_smooth (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    BetaSmooth (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda)) :=
  targetFullResidueBeta_contMDiff m hm lambda

private theorem family_beta_smooth (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (tau : ℝ) : BetaSmooth (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau) := by
  have hR := reference_beta_smooth m hm lambda.val
  have hA := residue_beta_smooth m hm lambda
  unfold BetaSmooth at hR hA ⊢
  have hout := hR.add ((contMDiff_const (c := (1-chi tau))).mul (hA.sub hR))
  apply hout.congr
  intro z
  rfl

theorem reference_longitude_smooth (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    BetaSmooth (sourceBeta m hm omega (targetReferenceBeta m hm omega)) :=
  sourceBeta_contMDiff m hm omega _ (reference_beta_smooth m hm omega)

theorem full_native_longitude_smooth (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    BetaSmooth (sourceBeta m hm (birthPhaseAngle m t.val/(2*Real.pi)) (targetFullNativeBeta m hm t)) :=
  sourceBeta_contMDiff m hm _ _ (full_beta_smooth m hm t)

theorem residue_longitude_smooth (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    BetaSmooth (sourceBeta m hm lambda.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda))) :=
  sourceBeta_contMDiff m hm lambda.val _ (residue_beta_smooth m hm lambda)

theorem family_longitude_smooth (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (tau : ℝ) :
    BetaSmooth (sourceBeta m hm lambda.val (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau)) :=
  sourceBeta_contMDiff m hm lambda.val _ (family_beta_smooth m hm lambda chi tau)

def referenceB (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    ChernSimonsFunctional.SmoothForm (sourceRepresentative m) :=
  normalize m hm omega (targetReferenceBeta m hm omega) (reference_beta_smooth m hm omega)
    (SourceNFScalarReadbackV2.sourceReferenceAF m hm omega)

def fullNativeB (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    ChernSimonsFunctional.SmoothForm (sourceRepresentative m) :=
  normalize m hm (birthPhaseAngle m t.val / (2*Real.pi)) (targetFullNativeBeta m hm t)
    (full_beta_smooth m hm t) (SourceNFScalarReadbackV2.sourceFullNativeAF m hm t)

def residueB (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    ChernSimonsFunctional.SmoothForm (sourceRepresentative m) :=
  normalize m hm lambda.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda))
    (residue_beta_smooth m hm lambda) (SourceNFScalarReadbackV2.sourceResidueAF m hm lambda)

def familyB (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ) :
    ChernSimonsFunctional.SmoothForm (sourceRepresentative m) :=
  normalize m hm lambda.val (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau)
    (family_beta_smooth m hm lambda chi tau) (fixedFamily m hm lambda chi tau)

theorem reference_collar (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    NativeCollarNormalForm (sourceRepresentative m) (referenceB m hm omega).form omega
      (sourceBeta m hm omega (targetReferenceBeta m hm omega)) (r0 m hm) :=
  normalized_native_from_scalar m hm omega (targetReferenceBeta m hm omega)
    (reference_beta_smooth m hm omega) (SourceNFScalarReadbackV2.sourceReferenceAF m hm omega)
    (SourceNFScalarReadbackV2.reference_scalar_readback m hm omega)

theorem full_native_collar (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    NativeCollarNormalForm (sourceRepresentative m) (fullNativeB m hm t).form
      (birthPhaseAngle m t.val / (2*Real.pi))
      (sourceBeta m hm (birthPhaseAngle m t.val / (2*Real.pi)) (targetFullNativeBeta m hm t)) (r0 m hm) :=
  normalized_native_from_scalar m hm _ (targetFullNativeBeta m hm t) (full_beta_smooth m hm t)
    (SourceNFScalarReadbackV2.sourceFullNativeAF m hm t)
    (SourceNFScalarReadbackV2.full_native_scalar_readback m hm t)

theorem residue_collar (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    NativeCollarNormalForm (sourceRepresentative m) (residueB m hm lambda).form lambda.val
      (sourceBeta m hm lambda.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda))) (r0 m hm) :=
  normalized_native_from_scalar m hm lambda.val _ (residue_beta_smooth m hm lambda)
    (SourceNFScalarReadbackV2.sourceResidueAF m hm lambda)
    (SourceNFScalarReadbackV2.residue_scalar_readback m hm lambda)

theorem family_collar (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (tau : ℝ) :
    NativeCollarNormalForm (sourceRepresentative m) (familyB m hm lambda chi tau).form lambda.val
      (sourceBeta m hm lambda.val (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau)) (r0 m hm) :=
  normalized_native_from_scalar m hm lambda.val _ (family_beta_smooth m hm lambda chi tau)
    (fixedFamily m hm lambda chi tau) (SourceNFScalarReadbackV2.fixed_family_scalar_readback m hm lambda chi tau)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalCollarGaugeNormalization.LAST.txt" "G1:04:ACTUAL_ALL_PARAMETER_NF_NOT_PASS")
  Lean.logInfo "G1:04:ACTUAL_ALL_PARAMETER_NF_NOT_PASS"

theorem reference_compatible (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (n ell : ℕ)
    (hcompat : (n : ℝ)*omega=(ell : ℝ))
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < r0 m hm)
    (u : TangentSpace sourceModel x) :
    nativeRegularMatrix (sourceRepresentative m) n ell (referenceB m hm omega).form x u =
      sourceBeta m hm omega (targetReferenceBeta m hm omega) x.val.1
        (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u).1 • KnotHolonomy.Analysis.SU2AngularConnection.H :=
  nativeRegularMatrix_collar_compatible _ n ell _ omega hcompat _ (r0 m hm)
    (reference_collar m hm omega) x hx u

theorem full_native_compatible (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) (n ell : ℕ)
    (hcompat : (n : ℝ)*(birthPhaseAngle m t.val/(2*Real.pi))=(ell : ℝ))
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < r0 m hm)
    (u : TangentSpace sourceModel x) :
    nativeRegularMatrix (sourceRepresentative m) n ell (fullNativeB m hm t).form x u =
      sourceBeta m hm (birthPhaseAngle m t.val/(2*Real.pi)) (targetFullNativeBeta m hm t) x.val.1
        (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u).1 • KnotHolonomy.Analysis.SU2AngularConnection.H :=
  nativeRegularMatrix_collar_compatible _ n ell _ _ hcompat _ (r0 m hm)
    (full_native_collar m hm t) x hx u

theorem residue_compatible (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (n ell : ℕ)
    (hcompat : (n : ℝ)*lambda.val=(ell : ℝ))
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < r0 m hm)
    (u : TangentSpace sourceModel x) :
    nativeRegularMatrix (sourceRepresentative m) n ell (residueB m hm lambda).form x u =
      sourceBeta m hm lambda.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda)) x.val.1
        (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u).1 • KnotHolonomy.Analysis.SU2AngularConnection.H :=
  nativeRegularMatrix_collar_compatible _ n ell _ lambda.val hcompat _ (r0 m hm)
    (residue_collar m hm lambda) x hx u

theorem family_compatible (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (tau : ℝ) (n ell : ℕ) (hcompat : (n : ℝ)*lambda.val=(ell : ℝ))
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < r0 m hm)
    (u : TangentSpace sourceModel x) :
    nativeRegularMatrix (sourceRepresentative m) n ell (familyB m hm lambda chi tau).form x u =
      sourceBeta m hm lambda.val (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau) x.val.1
        (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u).1 • KnotHolonomy.Analysis.SU2AngularConnection.H :=
  nativeRegularMatrix_collar_compatible _ n ell _ lambda.val hcompat _ (r0 m hm)
    (family_collar m hm lambda chi tau) x hx u

/- Actual typed Data values and whole-function RHS checks. -/
theorem CircleForm_readback :
    @CircleForm = ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.CircleForm : Type)

theorem BetaSmooth_readback :
    @BetaSmooth = (fun (beta : CircleForm) =>
  ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
    (fun v : TangentBundle (𝓡 1) Circle => beta v.proj v.2)) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.BetaSmooth : ∀ (beta : CircleForm),
  Prop)

theorem sourceRadius_readback :
    @sourceRadius = (fun (m : ℕ) (hm : 2 ≤ m) =>
  SourceNFScalarReadbackV2.sourceNFRadius m hm) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.sourceRadius : ∀ (m : ℕ) (hm : 2 ≤ m),
  ℝ)

theorem r0_readback :
    @r0 = (fun (m : ℕ) (hm : 2 ≤ m) =>
  sourceRadius m hm / 16) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.r0 : ∀ (m : ℕ) (hm : 2 ≤ m),
  ℝ)

theorem r1_readback :
    @r1 = (fun (m : ℕ) (hm : 2 ≤ m) =>
  sourceRadius m hm / 8) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.r1 : ∀ (m : ℕ) (hm : 2 ≤ m),
  ℝ)

theorem r2_readback :
    @r2 = (fun (m : ℕ) (hm : 2 ≤ m) =>
  sourceRadius m hm / 4) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.r2 : ∀ (m : ℕ) (hm : 2 ≤ m),
  ℝ)

theorem radialScale_readback :
    @radialScale = (fun (m : ℕ) (hm : 2 ≤ m) =>
  8 * outerRadius (sourceRepresentative m) / sourceRadius m hm) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.radialScale : ∀ (m : ℕ) (hm : 2 ≤ m),
  ℝ)

theorem cutoff_readback :
    @cutoff = (fun (m : ℕ) (hm : 2 ≤ m) (z : E2) =>
  radialCutoff (sourceRepresentative m) (radialScale m hm • z)) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.cutoff : ∀ (m : ℕ) (hm : 2 ≤ m) (z : E2),
  ℝ)

theorem extensionDomain_readback :
    @extensionDomain = (fun (m : ℕ) (hm : 2 ≤ m) =>
  puncturedTube (sourceRepresentative m) ∩
    {p | ‖(tubeInverse (sourceRepresentative m) p).2‖ < r2 m hm}) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.extensionDomain : ∀ (m : ℕ) (hm : 2 ≤ m),
  Set (Complement (sourceRepresentative m)))

theorem extensionRegion_readback :
    @extensionRegion = (fun (m : ℕ) (hm : 2 ≤ m) =>
  ((↑) : Complement (sourceRepresentative m) → S3) ⁻¹'
    (tubeMap (sourceRepresentative m) '' closedRadialDomain (r1 m hm))) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.extensionRegion : ∀ (m : ℕ) (hm : 2 ≤ m),
  Set (Complement (sourceRepresentative m)))

theorem sourceCorrection_readback :
    @sourceCorrection = (fun (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) (p : Source) =>
  omega * normalAngle m hm p - betaClockPrimitive m hm beta p) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.sourceCorrection : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) (p : Source),
  ℝ)

theorem globalCorrection_readback :
    @globalCorrection = (fun (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm)
    (p : Complement (sourceRepresentative m)) =>
  by
  classical
  exact if p ∈ extensionDomain m hm then
    cutoff m hm (tubeInverse (sourceRepresentative m) p).2 *
      sourceCorrection m hm omega beta (tubeInverse (sourceRepresentative m) p) else 0) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.globalCorrection : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm)
    (p : Complement (sourceRepresentative m)),
  ℝ)

theorem gaugeFunction_readback :
    @gaugeFunction = (fun (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm)
    (p : Complement (sourceRepresentative m)) =>
  SU2Characters.meridian (globalCorrection m hm omega beta p)) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.gaugeFunction : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm)
    (p : Complement (sourceRepresentative m)),
  SU2)

theorem smoothGauge_readback :
    @smoothGauge = (fun (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) (hb : BetaSmooth beta) =>
  ⟨gaugeFunction m hm omega beta, gaugeFunction_contMDiff m hm omega beta hb⟩) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.smoothGauge : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) (hb : BetaSmooth beta),
  KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (sourceRepresentative m))

theorem normalize_readback :
    @normalize = (fun (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) (hb : BetaSmooth beta)
    (A : ChernSimonsFunctional.SmoothForm (sourceRepresentative m)) =>
  {
    form := manifoldGaugeTransform (𝓡 3) A.form (gaugeFunction m hm omega beta)
    mem_su2 := fun p u => manifoldGaugeTransform_mem_su2 (𝓡 3) A.form _ p u
      (A.mem_su2 p u) ((gaugeFunction_contMDiff m hm omega beta hb).mdifferentiable (by simp) p)
    smooth := manifoldGaugeTransform_contMDiff (𝓡 3) A.form _ A.smooth
      (gaugeFunction_contMDiff m hm omega beta hb)
  }) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.normalize : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) (hb : BetaSmooth beta)
    (A : ChernSimonsFunctional.SmoothForm (sourceRepresentative m)),
  ChernSimonsFunctional.SmoothForm (sourceRepresentative m))

theorem sourceBeta_readback :
    @sourceBeta = (fun (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) (s : Circle) =>
  omega • phaseMaurer m hm s -
    (beta (TwoBoxSourceClock.sourceDiffeomorph m s)).comp
      (mfderiv (𝓡 1) (𝓡 1) (TwoBoxSourceClock.sourceDiffeomorph m) s)) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.sourceBeta : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : CircleForm) (s : Circle),
  TangentSpace (𝓡 1) s →L[ℝ] ℝ)

theorem sourceBasepoint_readback :
    @sourceBasepoint = (fun (m : ℕ) =>
  KnotExterior.exteriorInclusion (sourceRepresentative m) (KnotExterior.boundaryPoint (sourceRepresentative m))) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.sourceBasepoint : ∀ (m : ℕ),
  Complement (sourceRepresentative m))

theorem referenceB_readback :
    @referenceB = (fun (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) =>
  normalize m hm omega (targetReferenceBeta m hm omega) (reference_beta_smooth m hm omega)
    (SourceNFScalarReadbackV2.sourceReferenceAF m hm omega)) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.referenceB : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ),
  ChernSimonsFunctional.SmoothForm (sourceRepresentative m))

theorem fullNativeB_readback :
    @fullNativeB = (fun (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) =>
  normalize m hm (birthPhaseAngle m t.val / (2*Real.pi)) (targetFullNativeBeta m hm t)
    (full_beta_smooth m hm t) (SourceNFScalarReadbackV2.sourceFullNativeAF m hm t)) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.fullNativeB : ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm),
  ChernSimonsFunctional.SmoothForm (sourceRepresentative m))

theorem residueB_readback :
    @residueB = (fun (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) =>
  normalize m hm lambda.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda))
    (residue_beta_smooth m hm lambda) (SourceNFScalarReadbackV2.sourceResidueAF m hm lambda)) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.residueB : ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m),
  ChernSimonsFunctional.SmoothForm (sourceRepresentative m))

theorem familyB_readback :
    @familyB = (fun (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ) =>
  normalize m hm lambda.val (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau)
    (family_beta_smooth m hm lambda chi tau) (fixedFamily m hm lambda chi tau)) := rfl

#check (@KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.familyB : ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ),
  ChernSimonsFunctional.SmoothForm (sourceRepresentative m))

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalCollarGaugeNormalization.LAST.txt" "G1:05:SOURCE_EOF_NOT_PASS")
  Lean.logInfo "G1:05:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
attribute [local instance] KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

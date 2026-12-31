import KnotHolonomy.ProofExecution20261021.SourceNativePullbackNaturality
import KnotHolonomy.Dots.Development.FlatCorrespondence.FrameGaugeTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFlatHolonomy
import Mathlib.Tactic

/-! Actual mixed-base covering naturality of the unchanged native framed pullback.
This is a draft. The actual source-flat supplier remains the pending naturality
parent. No native run before Root gate/registration and exact parent availability.
All paths below are the original continuous paths and homotopy quotients.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle unitInterval Function
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open ManifoldConnections GaugeGeometry FlatCorrespondence
open KnotHolonomy.ProofExecution20261021.SourceNativePullbackNaturality

namespace KnotHolonomy.ProofExecution20261021.SourceFlatTransportPullback
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology

variable {K L : Representative}
  (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (g : SU2)
  (A : ChernSimonsFunctional.SmoothForm L)
  (hflat : ∀ y, complementCurvature L A.form y = 0)

run_cmd do
  liftM <| IO.FS.createDirAll "temp"
  liftM <| IO.FS.writeFile "temp/SourceFlatTransportPullback.LAST.txt" "SOURCE_FLAT_PULLBACK_START_NOT_PASS"
  Lean.logInfo "SOURCE_FLAT_PULLBACK_START_NOT_PASS"

/-- Canonical source data use the actual source flatness proved from target flatness. -/
abbrev sourceCover : SimplyConnectedOpenCover (Complement K) (Complement K) :=
  complementParallelCover K (framedPullback e g A).form (framedPullback e g A).mem_su2
    (framedPullback e g A).smooth (framedPullback_flat e g A hflat)
abbrev sourceFrame (i x : Complement K) : SU2 :=
  complementParallelFrame K (framedPullback e g A).form (framedPullback e g A).mem_su2
    (framedPullback e g A).smooth (framedPullback_flat e g A hflat) i x
abbrev sourceCore : FiberBundleCore (Complement K) (Complement K) (DiscretePrimitiveFiber SU2) :=
  complementFlatFrameCoverCore K (framedPullback e g A).form (framedPullback e g A).mem_su2
    (framedPullback e g A).smooth (framedPullback_flat e g A hflat)

abbrev targetCover : SimplyConnectedOpenCover (Complement L) (Complement L) :=
  complementParallelCover L A.form A.mem_su2 A.smooth hflat
abbrev targetFrame (j y : Complement L) : SU2 :=
  complementParallelFrame L A.form A.mem_su2 A.smooth hflat j y
abbrev targetCore : FiberBundleCore (Complement L) (Complement L) (DiscretePrimitiveFiber SU2) :=
  complementFlatFrameCoverCore L A.form A.mem_su2 A.smooth hflat

def sourcePhysical (z : (sourceCore e g A hflat).TotalSpace) : SU2 :=
  sourceFrame e g A hflat ((sourceCover e g A hflat).indexAt z.proj) z.proj *
    discreteBundleValue (sourceCore e g A hflat) z

def targetPhysical (z : (targetCore A hflat).TotalSpace) : SU2 :=
  targetFrame A hflat ((targetCover A hflat).indexAt z.proj) z.proj *
    discreteBundleValue (targetCore A hflat) z

/-- The pulled local frame is g U_j(e x), with no extra right factor. -/
def pulledLocalFrame (j : Complement L) (x : Complement K) : SU2 :=
  g * targetFrame A hflat j (e x)

/-- The full-group coefficient, on the genuine mixed-base patch overlap. -/
def mixedCoefficient (i : Complement K) (j : Complement L) (x : Complement K) : SU2 :=
  parallelFrameChange (sourceFrame e g A hflat i) (pulledLocalFrame e g A hflat j) x

/-- R1: actual matrix differentiability is supplied on the exact target domain. -/
theorem pulledLocalFrame_mdifferentiableAt (j : Complement L) (x : Complement K)
    (hx : e x ∈ (targetCover A hflat).baseSet j) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2)
      (fun y => (pulledLocalFrame e g A hflat j y : Matrix2)) x := by
  have hu := complementParallelFrame_mdifferentiableAt L A.form A.mem_su2 A.smooth hflat j (e x) hx
  have he := e.contMDiff.mdifferentiable (by simp) x
  exact matrix_mdifferentiableAt_mul (𝓡 3) mdifferentiableAt_const (hu.comp x he)

/-- R1: the actual native PDE of g U_j o e for the unchanged framedPullback. -/
theorem pulledLocalFrame_mvfderiv (j : Complement L) (x : Complement K)
    (hx : e x ∈ (targetCover A hflat).baseSet j) (u : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (pulledLocalFrame e g A hflat j y : Matrix2)) x u =
      -((framedPullback e g A).form x u * (pulledLocalFrame e g A hflat j x : Matrix2)) := by
  have hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2)
      (fun q : Complement L => (targetFrame A hflat j q : Matrix2)) (e x) :=
    complementParallelFrame_mdifferentiableAt L A.form A.mem_su2 A.smooth hflat j (e x) hx
  have he := e.contMDiff.mdifferentiable (by simp) x
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2)
      (fun _ : Complement K => (g : Matrix2)) x := mdifferentiableAt_const
  have hgu : ((g⁻¹ : SU2) : Matrix2) * (g : Matrix2) = 1 := by
    change ((g⁻¹ * g : SU2) : Matrix2) = 1
    simp
  change mvfderiv (𝓡 3)
    (fun y => (g : Matrix2) * (targetFrame A hflat j (e y) : Matrix2)) x u = _
  rw [matrix_mvfderiv_mul_apply (𝓡 3)
      (f := fun _ : Complement K => (g : Matrix2))
      (h := fun y : Complement K => (targetFrame A hflat j (e y) : Matrix2))
      u hg (hu.comp x he),
    mvfderiv_const, zero_apply, zero_mul, zero_add]
  have hchain :
      mvfderiv (𝓡 3) (fun y : Complement K => (targetFrame A hflat j (e y) : Matrix2)) x u =
      mvfderiv (𝓡 3) (fun q : Complement L => (targetFrame A hflat j q : Matrix2))
        (e x) (mfderiv (𝓡 3) (𝓡 3) e x u) :=
    mvfderiv_comp_apply
      (f := (e : Complement K → Complement L))
      (g := fun q : Complement L => (targetFrame A hflat j q : Matrix2)) x hu he u
  have hparallel :
      mvfderiv (𝓡 3) (fun q : Complement L => (targetFrame A hflat j q : Matrix2))
        (e x) (mfderiv (𝓡 3) (𝓡 3) e x u) =
      -(A.form (e x) (mfderiv (𝓡 3) (𝓡 3) e x u) * (targetFrame A hflat j (e x) : Matrix2)) :=
    complementParallelFrame_mvfderiv L A.form A.mem_su2 A.smooth hflat j (e x) hx
      (mfderiv (𝓡 3) (𝓡 3) e x u)
  rw [hchain, hparallel, framedPullback_apply]
  change (g : Matrix2) *
    (-(A.form (e x) (mfderiv (𝓡 3) (𝓡 3) e x u) * (targetFrame A hflat j (e x) : Matrix2))) =
    -(((g : Matrix2) * A.form (e x) (mfderiv (𝓡 3) (𝓡 3) e x u) * (g⁻¹ : SU2)) *
      ((g : Matrix2) * (targetFrame A hflat j (e x) : Matrix2)))
  rw [mul_neg]
  congr 1
  rw [mul_assoc ((g : Matrix2) * A.form (e x) (mfderiv (𝓡 3) (𝓡 3) e x u))
    ((g⁻¹ : SU2) : Matrix2) ((g : Matrix2) * (targetFrame A hflat j (e x) : Matrix2)),
    ← mul_assoc ((g⁻¹ : SU2) : Matrix2) (g : Matrix2) (targetFrame A hflat j (e x) : Matrix2),
    hgu, one_mul, mul_assoc]

run_cmd do
  liftM <| IO.FS.writeFile "temp/SourceFlatTransportPullback.LAST.txt" "SOURCE_FLAT_PULLBACK_R1_PDE_BOUNDARY_NOT_PASS"
  Lean.logInfo "SOURCE_FLAT_PULLBACK_R1_PDE_BOUNDARY_NOT_PASS"

/-- R2: real local PDEs supply a coefficient germ on the mixed-base open overlap. -/
theorem mixedCoefficient_germ (i : Complement K) (j : Complement L) {x : Complement K}
    (hx : x ∈ (sourceCover e g A hflat).baseSet i ∩
      e ⁻¹' (targetCover A hflat).baseSet j) :
    (fun y => mixedCoefficient e g A hflat i j y) =ᶠ[𝓝 x]
      (fun _ => mixedCoefficient e g A hflat i j x) := by
  let S := (sourceCover e g A hflat).baseSet i ∩ e ⁻¹' (targetCover A hflat).baseSet j
  have hs : IsOpen S := ((sourceCover e g A hflat).isOpen_baseSet i).inter
    (((targetCover A hflat).isOpen_baseSet j).preimage e.toHomeomorph.continuous)
  have hc := parallelFrameChange_locallyConstant (E := ComplementCoordinates)
    (framedPullback e g A).form (sourceFrame e g A hflat i) (pulledLocalFrame e g A hflat j) hs
    (fun y hy => complementParallelFrame_mdifferentiableAt K
      (framedPullback e g A).form (framedPullback e g A).mem_su2 (framedPullback e g A).smooth
      (framedPullback_flat e g A hflat) i y hy.1)
    (fun y hy => pulledLocalFrame_mdifferentiableAt e g A hflat j y hy.2)
    (fun y hy => complementParallelFrame_mvfderiv K
      (framedPullback e g A).form (framedPullback e g A).mem_su2 (framedPullback e g A).smooth
      (framedPullback_flat e g A hflat) i y hy.1)
    (fun y hy => pulledLocalFrame_mvfderiv e g A hflat j y hy.2)
  have hw := (eventually_nhds_subtype_iff S (⟨x, hx⟩ : S)
    (fun y => mixedCoefficient e g A hflat i j y = mixedCoefficient e g A hflat i j x)).mp
      (hc.eventually_eq ⟨x, hx⟩)
  change ∀ᶠ y in 𝓝 x, mixedCoefficient e g A hflat i j y = mixedCoefficient e g A hflat i j x
  simpa only [hs.nhdsWithin_eq hx] using hw

/-- The literal mixed-base map on the existing actual canonical total spaces. -/
def mixedCoverMap (z : (sourceCore e g A hflat).TotalSpace) : (targetCore A hflat).TotalSpace :=
  ⟨e z.proj, ⟨(targetFrame A hflat ((targetCover A hflat).indexAt (e z.proj)) (e z.proj))⁻¹ *
    (g⁻¹ * sourcePhysical e g A hflat z * g)⟩⟩

@[simp] theorem mixedCoverMap_proj (z : (sourceCore e g A hflat).TotalSpace) :
    (mixedCoverMap e g A hflat z).proj = e z.proj := rfl

theorem mixedCoverMap_physical (z : (sourceCore e g A hflat).TotalSpace) :
    targetPhysical A hflat (mixedCoverMap e g A hflat z) =
      g⁻¹ * sourcePhysical e g A hflat z * g := by
  change targetFrame A hflat ((targetCover A hflat).indexAt (e z.proj)) (e z.proj) *
    ((targetFrame A hflat ((targetCover A hflat).indexAt (e z.proj)) (e z.proj))⁻¹ *
      (g⁻¹ * sourcePhysical e g A hflat z * g)) = _
  exact mul_inv_cancel_left _ _

private theorem sourcePhysical_localTriv (i : Complement K)
    (z : (sourceCore e g A hflat).TotalSpace) :
    sourcePhysical e g A hflat z = sourceFrame e g A hflat i z.proj *
      ((sourceCore e g A hflat).localTriv i z).2.value :=
  parallelFrameCoverValue_localTriv (E := ComplementCoordinates) (sourceCover e g A hflat)
    (framedPullback e g A).form (sourceFrame e g A hflat)
    (complementParallelFrame_mdifferentiableAt K (framedPullback e g A).form
      (framedPullback e g A).mem_su2 (framedPullback e g A).smooth (framedPullback_flat e g A hflat))
    (complementParallelFrame_mvfderiv K (framedPullback e g A).form
      (framedPullback e g A).mem_su2 (framedPullback e g A).smooth (framedPullback_flat e g A hflat)) i z

/-- Exact chart-coordinate identity, valid even before imposing overlap membership. -/
theorem mixedCoverMap_localTriv (i : Complement K) (j : Complement L)
    (z : (sourceCore e g A hflat).TotalSpace) :
    ((targetCore A hflat).localTriv j (mixedCoverMap e g A hflat z)).2 =
      ⟨mixedCoefficient e g A hflat i j z.proj *
        ((sourceCore e g A hflat).localTriv i z).2.value * g⟩ := by
  apply DiscretePrimitiveFiber.ext
  change ((targetFrame A hflat j (e z.proj))⁻¹ *
    targetFrame A hflat ((targetCover A hflat).indexAt (e z.proj)) (e z.proj)) *
      ((targetFrame A hflat ((targetCover A hflat).indexAt (e z.proj)) (e z.proj))⁻¹ *
        (g⁻¹ * sourcePhysical e g A hflat z * g)) = _
  rw [sourcePhysical_localTriv e g A hflat i]
  simp only [mixedCoefficient, pulledLocalFrame, parallelFrameChange,
    mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- R2: continuity in the actual discrete covering topology, from PDE-derived
coefficient germs and source discrete-coordinate germs, not matrix continuity. -/
theorem mixedCoverMap_continuous : Continuous (mixedCoverMap e g A hflat) := by
  apply continuous_discreteCurve_of_local_germs (targetCore A hflat)
  · exact e.toHomeomorph.continuous.comp (sourceCore e g A hflat).continuous_proj
  · intro z j hj
    let i := (sourceCover e g A hflat).indexAt z.proj
    have hi : z.proj ∈ (sourceCover e g A hflat).baseSet i :=
      (sourceCover e g A hflat).mem_baseSet_at z.proj
    have hc := mixedCoefficient_germ e g A hflat i j (x := z.proj) ⟨hi, hj⟩
    have hp := (sourceCore e g A hflat).continuous_proj.continuousAt (x := z)
    have hcomp := hp.eventually hc
    have hz := discreteCurve_local_germ (sourceCore e g A hflat) (fun w => w) continuous_id z i hi
    filter_upwards [hcomp, hz] with w hw hw'
    rw [mixedCoverMap_localTriv e g A hflat i j,
      mixedCoverMap_localTriv e g A hflat i j, hw, hw']

run_cmd do
  liftM <| IO.FS.writeFile "temp/SourceFlatTransportPullback.LAST.txt" "SOURCE_FLAT_PULLBACK_R2_DISCRETE_CONTINUITY_BOUNDARY_NOT_PASS"
  Lean.logInfo "SOURCE_FLAT_PULLBACK_R2_DISCRETE_CONTINUITY_BOUNDARY_NOT_PASS"

/-- R3: every actual continuous source lift maps to the target native lift.
The initial distinguished coordinate is computed from the actual physical value. -/
theorem mixedPathLift_covariance {b z : Complement K} (γ : Path b z) (v : SU2) :
    (fun t => mixedCoverMap e g A hflat (discretePathLift (sourceCore e g A hflat) γ v t)) =
      discretePathLift (targetCore A hflat) (γ.map e.toHomeomorph.continuous)
        ((targetFrame A hflat ((targetCover A hflat).indexAt (e b)) (e b))⁻¹ *
          (g⁻¹ * (sourceFrame e g A hflat ((sourceCover e g A hflat).indexAt b) b * v) * g)) := by
  apply discretePathLift_unique (targetCore A hflat) (γ.map e.toHomeomorph.continuous)
  · exact (mixedCoverMap_continuous e g A hflat).comp
      (discretePathLift (sourceCore e g A hflat) γ v).continuous
  · intro t
    change e ((discretePathLift (sourceCore e g A hflat) γ v t).proj) = e (γ t)
    exact congrArg e (discretePathLift_projection (sourceCore e g A hflat) γ v t)
  · rw [discretePathLift_zero]
    rfl

run_cmd do
  liftM <| IO.FS.writeFile "temp/SourceFlatTransportPullback.LAST.txt" "SOURCE_FLAT_PULLBACK_R3_CONTINUOUS_LIFT_BOUNDARY_NOT_PASS"
  Lean.logInfo "SOURCE_FLAT_PULLBACK_R3_CONTINUOUS_LIFT_BOUNDARY_NOT_PASS"

/-- R4: the original continuous-path quotient monodromy, in exact distinguished
coordinates. The two bases are genuinely different. -/
theorem mixedMonodromy_covariance {b z : Complement K}
    (P : Path.Homotopic.Quotient b z) (v : SU2) :
    (targetFrame A hflat ((targetCover A hflat).indexAt (e z)) (e z))⁻¹ *
      (g⁻¹ * (sourceFrame e g A hflat ((sourceCover e g A hflat).indexAt z) z *
        discreteMonodromyValue (sourceCore e g A hflat) P v) * g) =
    discreteMonodromyValue (targetCore A hflat)
      (P.map ⟨e, e.toHomeomorph.continuous⟩)
      ((targetFrame A hflat ((targetCover A hflat).indexAt (e b)) (e b))⁻¹ *
        (g⁻¹ * (sourceFrame e g A hflat ((sourceCover e g A hflat).indexAt b) b * v) * g)) := by
  induction P using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [← Path.Homotopic.Quotient.mk_map,
    discreteMonodromyValue_path, discreteMonodromyValue_path]
  have he := congrArg (discreteBundleValue (targetCore A hflat))
    (congrFun (mixedPathLift_covariance e g A hflat γ v) 1)
  change (targetFrame A hflat
      ((targetCover A hflat).indexAt (e (discretePathLift (sourceCore e g A hflat) γ v 1).proj))
      (e (discretePathLift (sourceCore e g A hflat) γ v 1).proj))⁻¹ *
    (g⁻¹ *
      (sourceFrame e g A hflat
        ((sourceCover e g A hflat).indexAt (discretePathLift (sourceCore e g A hflat) γ v 1).proj)
        (discretePathLift (sourceCore e g A hflat) γ v 1).proj *
        discreteBundleValue (sourceCore e g A hflat) (discretePathLift (sourceCore e g A hflat) γ v 1)) * g) = _ at he
  rw [discretePathLift_projection, γ.target] at he
  exact he

/-- R4: actual native transport naturality on ALL original continuous path classes.
Source flatness is the actual theorem applied to original target flatness. -/
theorem complementFlatTransport_covariance {b z : Complement K}
    (P : Path.Homotopic.Quotient b z) :
    complementFlatTransport K (framedPullback e g A).form (framedPullback e g A).mem_su2
      (framedPullback e g A).smooth (framedPullback_flat e g A hflat) P =
      g * complementFlatTransport L A.form A.mem_su2 A.smooth hflat
        (P.map ⟨e, e.toHomeomorph.continuous⟩) * g⁻¹ := by
  have hm := mixedMonodromy_covariance e g A hflat P
    (sourceFrame e g A hflat ((sourceCover e g A hflat).indexAt b) b)⁻¹
  simp only [mul_inv_cancel, mul_one, inv_mul_cancel] at hm
  have he := congrArg (fun w : SU2 =>
    g * (targetFrame A hflat ((targetCover A hflat).indexAt (e z)) (e z) * w) * g⁻¹) hm
  change sourceFrame e g A hflat ((sourceCover e g A hflat).indexAt z) z *
      discreteMonodromyValue (sourceCore e g A hflat) P
        (sourceFrame e g A hflat ((sourceCover e g A hflat).indexAt b) b)⁻¹ =
    g * (targetFrame A hflat ((targetCover A hflat).indexAt (e z)) (e z) *
      discreteMonodromyValue (targetCore A hflat) (P.map ⟨e, e.toHomeomorph.continuous⟩)
        (targetFrame A hflat ((targetCover A hflat).indexAt (e b)) (e b))⁻¹) * g⁻¹
  simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, mul_one] using he

/-- The based full holonomy corollary retains target base e(b), not an unrelated
canonical target point, and keeps the full SU2 center. -/
theorem complementFlatHolonomy_covariance (b : Complement K)
    (γ : FundamentalGroup (Complement K) b) :
    complementFlatHolonomy K (framedPullback e g A).form (framedPullback e g A).mem_su2
      (framedPullback e g A).smooth (framedPullback_flat e g A hflat) b γ =
      g * complementFlatHolonomy L A.form A.mem_su2 A.smooth hflat (e b)
        (FundamentalGroup.map ⟨e, e.toHomeomorph.continuous⟩ b γ) * g⁻¹ := by
  exact complementFlatTransport_covariance e g A hflat γ

run_cmd do
  liftM <| IO.FS.writeFile "temp/SourceFlatTransportPullback.LAST.txt" "SOURCE_FLAT_PULLBACK_R4_QUOTIENT_AND_HOLONOMY_BOUNDARY_NOT_PASS"
  Lean.logInfo "SOURCE_FLAT_PULLBACK_R4_QUOTIENT_AND_HOLONOMY_BOUNDARY_NOT_PASS"
run_cmd do
  liftM <| IO.FS.writeFile "temp/SourceFlatTransportPullback.LAST.txt" "SOURCE_EOF"
  Lean.logInfo "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261021.SourceFlatTransportPullback

/- The exact original module-local instances also govern appended whole types. -/
attribute [local instance] KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology

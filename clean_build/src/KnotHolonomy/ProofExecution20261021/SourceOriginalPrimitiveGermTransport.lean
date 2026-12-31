import KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport
import KnotHolonomy.ProofExecution20261021.SourcePhysicalDifferentialTransport
import KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveClassIndependence
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrincipalReconstruction
import KnotHolonomy.ProofExecution20261021.SourceOriginalClosedPullback
import Mathlib.Tactic

/-! Actual original primitive germs for the unchanged fixed F/W model.
The shared public record has only A/flat/paths/originalB. Canonical constructions
supply every frame/primitive input. New generic proofs and actual endpoints are
implementation drafts; Root full-source gate and official registration precede Native. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
open Set Function Filter Topology Manifold Bundle FiberBundle unitInterval
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open ManifoldConnections GaugeGeometry RepresentationDeformation FlatCorrespondence
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone
open SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
open KnotHolonomy.ProofExecution20261021
open SourceNativePullbackNaturality SourceCanonicalHolonomyReadback SourceAdjointH1Transport
open SourceSmoothCoreTransport SourcePhysicalDifferentialTransport

namespace KnotHolonomy.ProofExecution20261021.SourceOriginalPrimitiveGermTransport
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
local instance originalDeRhamAdjointModule : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul


run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_START_NOT_PASS")
  Lean.logInfo "GERM_START_NOT_PASS"

structure PrimitiveData (K : Representative) (b : Complement K) where
  A : ChernSimonsFunctional.SmoothForm K
  flat : ∀ x, complementCurvature K A.form x = 0
  paths : (x : Complement K) → Path.Homotopic.Quotient b x
  B : complementOriginalClosedOneForms K A.form A.mem_su2

namespace PrimitiveData
variable {K : Representative} {b : Complement K} (P : PrimitiveData K b)
local instance : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K

abbrev rho := complementFlatHolonomy K P.A.form P.A.mem_su2 P.A.smooth P.flat b
abbrev cover (P : PrimitiveData K b) :
    SimplyConnectedOpenCover (Complement K) (Complement K) := complementSimplyConnectedOpenCover K
private theorem cover_value : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b),
    cover P = complementSimplyConnectedOpenCover K := by
  intro K b P
  rfl
abbrev linearCore := complementAdjointBundleCore K b P.paths P.rho
abbrev alpha : complementClosedOneForms K b P.paths P.rho :=
  (complementClosedReconstruction K P.A.form P.A.mem_su2 P.A.smooth P.flat b P.paths).symm P.B
def q (i : Complement K) : Complement K → su2 :=
  complementPrimitiveFunction K b P.paths P.rho i P.alpha.val
abbrev core : FiberBundleCore (Complement K) (Complement K) (DiscretePrimitiveFiber su2) :=
  adjointPrimitiveCore P.cover P.paths P.rho P.q
    (complementClosedOneForm_shift K b P.paths P.rho P.alpha)
def frame (i : Complement K) (x : Complement K) : SU2 :=
  transportedLocalFrame
    (complementParallelCover K P.A.form P.A.mem_su2 P.A.smooth P.flat)
    P.A.form (complementParallelFrame K P.A.form P.A.mem_su2 P.A.smooth P.flat)
    (complementParallelFrame_mdifferentiableAt K P.A.form P.A.mem_su2 P.A.smooth P.flat)
    (complementParallelFrame_mvfderiv K P.A.form P.A.mem_su2 P.A.smooth P.flat)
    P.cover P.paths i x
def baseFrame : SU2 := representationBaseFrame P.cover P.paths P.rho
def monodromy {x y : Complement K} (gamma : Path.Homotopic.Quotient x y) : su2 → su2 :=
  primitiveMonodromy P.cover P.paths P.rho P.q
    (complementClosedOneForm_shift K b P.paths P.rho P.alpha) gamma
def basedMonodromy (gamma : FundamentalGroup (Complement K) b) : su2 → su2 :=
  framedPrimitiveMonodromy P.cover P.paths P.rho P.q
    (complementClosedOneForm_shift K b P.paths P.rho P.alpha) gamma
def zeta : groupCohomology.cocycles₁ (adjointRep P.rho) :=
  complementClosedFormCocycle K b P.paths P.rho P.alpha


def physical (z : P.core.TotalSpace) : su2 :=
  adjointLinear (P.frame (P.cover.indexAt z.proj) z.proj)
    (P.q (P.cover.indexAt z.proj) z.proj + discreteBundleValue P.core z)



run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_FRAME_LAWS_BEGIN_NOT_PASS")
  Lean.logInfo "GERM_FRAME_LAWS_BEGIN_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem frame_mdifferentiable (i : Complement K) {x : Complement K}
    (hx : x ∈ P.cover.baseSet i) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2) (fun y => (P.frame i y : Matrix2)) x :=
  transportedLocalFrame_mdifferentiableAt _ _ _ _ _ _ _ i hx

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem frame_pde (i : Complement K) {x : Complement K}
    (hx : x ∈ P.cover.baseSet i) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (P.frame i y : Matrix2)) x v =
      -(P.A.form x v * (P.frame i x : Matrix2)) :=
  transportedLocalFrame_mvfderiv _ _ _ _ _ _ _ i hx v

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem frame_transition (i j : Complement K) (x : Complement K) :
    representationTransition P.cover P.paths P.rho i j x =
      (P.frame j x)⁻¹ * P.frame i x :=
  transportedLocalFrame_representationTransition _ _ _ _ _ _ _ i j x


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_FRAME_LAWS_END_NOT_PASS")
  Lean.logInfo "GERM_FRAME_LAWS_END_NOT_PASS"

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_Q_LAWS_BEGIN_NOT_PASS")
  Lean.logInfo "GERM_Q_LAWS_BEGIN_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem q_smooth (i : Complement K) {x : Complement K}
    (hx : x ∈ P.cover.baseSet i) : ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) ∞ (P.q i) x := by
  exact complementPrimitiveFunction_contMDiffAt K b P.paths P.rho i P.alpha.val
    (complementCoordinateForm_contDiffOn_of_smoothHom K b P.paths P.rho
      P.alpha.val P.alpha.val.contMDiff i)
    (complementNativeClosed_coordinateSymmetry K b P.paths P.rho P.alpha.val
      (complementCoordinateForm_contDiffOn_of_smoothHom K b P.paths P.rho
        P.alpha.val P.alpha.val.contMDiff)
      ((nativeSmoothOneForm_evaluation_contMDiff P.alpha.val).mdifferentiable (by simp))
      (complementClosedOneForm_native_closed K b P.paths P.rho P.alpha) i) hx

set_option maxHeartbeats 200000 in
set_option Elab.async false in
/-- The literal inverse-reconstruction coefficient, at every actual patch. -/
private theorem alpha_readback (i : Complement K) (x : Complement K)
    (v : TangentSpace (𝓡 3) x) :
    adjointLinear (P.frame i x)
      (P.linearCore.coordChange (P.linearCore.indexAt x) i x (P.alpha.val x v)) =
      P.B.val x v := by
  have hr := congrArg (fun B : complementOriginalClosedOneForms K P.A.form P.A.mem_su2 =>
    B.val x v)
    ((complementClosedReconstruction K P.A.form P.A.mem_su2 P.A.smooth P.flat b P.paths).apply_symm_apply P.B)
  change adjointLinear (P.frame (P.cover.indexAt x) x) (P.alpha.val x v) = P.B.val x v at hr
  change (adjointLinear (P.frame i x) *
    adjointLinear (representationTransition P.cover P.paths P.rho (P.cover.indexAt x) i x))
      (P.alpha.val x v) = P.B.val x v
  rw [P.frame_transition, ← adjointLinear_mul, mul_inv_cancel_left]
  exact hr

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem q_derivative (i : Complement K) {x : Complement K}
    (hx : x ∈ P.cover.baseSet i) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (P.q i) x v = adjointLinear (P.frame i x)⁻¹ (P.B.val x v) := by
  have hp := complementPrimitiveSection_covariantDerivative K b P.paths P.rho i P.alpha.val
    ((complementCoordinateForm_contDiffOn_of_smoothHom K b P.paths P.rho
      P.alpha.val P.alpha.val.contMDiff i).differentiableOn (by simp))
    (complementNativeClosed_coordinateSymmetry K b P.paths P.rho P.alpha.val
      (complementCoordinateForm_contDiffOn_of_smoothHom K b P.paths P.rho
        P.alpha.val P.alpha.val.contMDiff)
      ((nativeSmoothOneForm_evaluation_contMDiff P.alpha.val).mdifferentiable (by simp))
      (complementClosedOneForm_native_closed K b P.paths P.rho P.alpha) i) hx
  have hd := primitive_coordinate_derivative P.linearCore
    (fun j k _ hjk => adjointTransition_eventually_eq P.cover P.paths P.rho j k hjk)
    i (P.q i) hx ((P.q_smooth i hx).mdifferentiableAt (by simp)) (P.alpha.val x)
    (by
      dsimp only [linearCore, q, complementPrimitiveFunction]
      exact hp)
  rw [hd]
  change P.linearCore.coordChange (P.linearCore.indexAt x) i x (P.alpha.val x v) =
    adjointLinear (P.frame i x)⁻¹ (P.B.val x v)
  rw [← P.alpha_readback i x v, adjointLinear_inv_apply_cancel]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_Q_LAWS_END_NOT_PASS")
  Lean.logInfo "GERM_Q_LAWS_END_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in

private theorem native_values :
    P.rho = complementFlatHolonomy K P.A.form P.A.mem_su2 P.A.smooth P.flat b ∧
    P.linearCore = complementAdjointBundleCore K b P.paths P.rho ∧
    P.alpha = (complementClosedReconstruction K P.A.form P.A.mem_su2 P.A.smooth P.flat b P.paths).symm P.B ∧
    P.q = (fun i => complementPrimitiveFunction K b P.paths P.rho i P.alpha.val) ∧
    P.core = adjointPrimitiveCore P.cover P.paths P.rho P.q
      (complementClosedOneForm_shift K b P.paths P.rho P.alpha) ∧
    P.frame = transportedLocalFrame
      (complementParallelCover K P.A.form P.A.mem_su2 P.A.smooth P.flat)
      P.A.form (complementParallelFrame K P.A.form P.A.mem_su2 P.A.smooth P.flat)
      (complementParallelFrame_mdifferentiableAt K P.A.form P.A.mem_su2 P.A.smooth P.flat)
      (complementParallelFrame_mvfderiv K P.A.form P.A.mem_su2 P.A.smooth P.flat)
      P.cover P.paths ∧
    P.baseFrame = representationBaseFrame P.cover P.paths P.rho ∧
    P.basedMonodromy = framedPrimitiveMonodromy P.cover P.paths P.rho P.q
      (complementClosedOneForm_shift K b P.paths P.rho P.alpha) ∧
    P.zeta = complementClosedFormCocycle K b P.paths P.rho P.alpha ∧
    P.physical = (fun z : P.core.TotalSpace =>
      adjointLinear (P.frame (P.cover.indexAt z.proj) z.proj)
        (P.q (P.cover.indexAt z.proj) z.proj + discreteBundleValue P.core z)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem monodromy_value {x y : Complement K} :
    (fun gamma : Path.Homotopic.Quotient x y => P.monodromy gamma) =
      (fun gamma : Path.Homotopic.Quotient x y =>
        primitiveMonodromy P.cover P.paths P.rho P.q
          (complementClosedOneForm_shift K b P.paths P.rho P.alpha) gamma) := rfl

end PrimitiveData

def sourceData (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
    (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x)
    (BS : complementOriginalClosedOneForms (sourceRep m)
      (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
      (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2) :
    PrimitiveData (sourceRep m) (sourceBasepoint m) :=
  ⟨framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A,
    framedPullback_flat (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A hflat, pS, BS⟩
def targetData (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
    (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
    (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2) :
    PrimitiveData (targetRep m) (targetBasepoint m) := ⟨A, hflat, pT, BT⟩

/-- Exact full SU2 mixed frame coefficient, on the original two canonical covers. -/
def mixedCoefficient {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt)
    (i : Complement Ks) (j : Complement Kt) (x : Complement Ks) : SU2 :=
  (Pt.frame j (e x))⁻¹ * g⁻¹ * Ps.frame i x

/-- Exact affine offset of original primitive coordinates. -/
def mixedOffset {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt)
    (i : Complement Ks) (j : Complement Kt) (x : Complement Ks) : su2 :=
  adjointLinear (mixedCoefficient e g Ps Pt i j x) (Ps.q i x) - Pt.q j (e x)

set_option maxHeartbeats 200000 in
set_option Elab.async false in

private theorem sourceData_function :
    ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
      (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x),
      sourceData m hm A hflat pS =
        (fun BS => (⟨framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A,
          framedPullback_flat (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A hflat,
          pS, BS⟩ : PrimitiveData (sourceRep m) (sourceBasepoint m))) := by
  intro m hm A hflat pS
  rfl

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem targetData_function :
    ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
      (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y),
      targetData m hm A hflat pT =
        (fun BT => (⟨A,hflat,pT,BT⟩ : PrimitiveData (targetRep m) (targetBasepoint m))) := by
  intro m hm A hflat pT
  rfl

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem mixed_values {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt) :
    mixedCoefficient e g Ps Pt = (fun i j x => (Pt.frame j (e x))⁻¹ * g⁻¹ * Ps.frame i x) ∧
    mixedOffset e g Ps Pt = (fun i j x =>
      adjointLinear (mixedCoefficient e g Ps Pt i j x) (Ps.q i x) - Pt.q j (e x)) := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 200000 in
set_option Elab.async false in
/-- Full actual field readback, not an equality between different record types. -/
private theorem actual_record_values :
    ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
      (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
      (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x)
      (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2)
      (BS : complementOriginalClosedOneForms (sourceRep m)
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2),
      (sourceData m hm A hflat pS BS).A =
        framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A ∧
      (sourceData m hm A hflat pS BS).paths = pS ∧
      (sourceData m hm A hflat pS BS).B = BS ∧
      (targetData m hm A hflat pT BT).A = A ∧
      (targetData m hm A hflat pT BT).paths = pT ∧
      (targetData m hm A hflat pT BT).B = BT := by
  intro m hm A hflat pT pS BT BS
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 200000 in
set_option Elab.async false in
/-- Proposed actual supplier term; ordinary input supply, not germ proof. Unchecked draft. -/
private theorem actual_source_premises :
    ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
      (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
      (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x)
      (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2),
      ∃ BS : complementOriginalClosedOneForms (sourceRep m)
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2,
      (∀ (x : Complement (sourceRep m)) (v : TangentSpace (𝓡 3) x),
        (sourceData m hm A hflat pS BS).A.form x v =
          (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl
            (targetData m hm A hflat pT BT).A).form x v) ∧
      (∀ (x : Complement (sourceRep m)) (v : TangentSpace (𝓡 3) x),
        (sourceData m hm A hflat pS BS).B.val x v =
          adjointLinear SourceExistingFamilyTransport.sourceWeyl
            ((targetData m hm A hflat pT BT).B.val (fixedMap m hm x)
              (mfderiv (𝓡 3) (𝓡 3) (fixedMap m hm) x v))) := by
  intro m hm A hflat pT pS BT
  obtain ⟨BS, hBS⟩ :=
    SourceOriginalClosedPullback.actual_original_pullback_closed_exists m hm A BT
  refine ⟨BS, ?_, ?_⟩
  · intro x v
    rfl
  · exact hBS


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_ACTUAL_DATA_READBACK_NOT_PASS")
  Lean.logInfo "GERM_ACTUAL_DATA_READBACK_NOT_PASS"

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_GENERIC_FRAME_BEGIN_NOT_PASS")
  Lean.logInfo "GERM_GENERIC_FRAME_BEGIN_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in

private theorem generic_pulledFrame_mdifferentiable
    {Ks Kt : Representative} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Pt : PrimitiveData Kt bt) (j : Complement Kt) (x : Complement Ks)
    (hx : e x ∈ Pt.cover.baseSet j) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2)
      (fun y => ((g * Pt.frame j (e y) : SU2) : Matrix2)) x := by
  change MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2)
    (fun y => (g : Matrix2) * (Pt.frame j (e y) : Matrix2)) x
  exact matrix_mdifferentiableAt_mul (𝓡 3) mdifferentiableAt_const
    ((Pt.frame_mdifferentiable j hx).comp x (e.contMDiff.mdifferentiable (by simp) x))

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_GENERIC_FRAME_END_NOT_PASS")
  Lean.logInfo "GERM_GENERIC_FRAME_END_NOT_PASS"

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_GENERIC_PDE_BEGIN_NOT_PASS")
  Lean.logInfo "GERM_GENERIC_PDE_BEGIN_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in

private theorem generic_pulledFrame_pde
    {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt)
    (hA : ∀ (x : Complement Ks) (v : TangentSpace (𝓡 3) x),
      Ps.A.form x v = (framedPullback e g Pt.A).form x v)
    (j : Complement Kt) (x : Complement Ks) (hx : e x ∈ Pt.cover.baseSet j)
    (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => ((g * Pt.frame j (e y) : SU2) : Matrix2)) x v =
      -(Ps.A.form x v * ((g * Pt.frame j (e x) : SU2) : Matrix2)) := by
  have ht := Pt.frame_mdifferentiable j hx
  have he := e.contMDiff.mdifferentiable (by simp) x
  change mvfderiv (𝓡 3) (fun y => (g : Matrix2) * (Pt.frame j (e y) : Matrix2)) x v = _
  have hcomp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2)
      (fun y => (Pt.frame j (e y) : Matrix2)) x := ht.comp x he
  have hchain : mvfderiv (𝓡 3) (fun y => (Pt.frame j (e y) : Matrix2)) x v =
      -(Pt.A.form (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) * (Pt.frame j (e x) : Matrix2)) := by
    calc
      _ = mvfderiv (𝓡 3) (fun y => (Pt.frame j y : Matrix2)) (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x v) := by
        exact mvfderiv_comp_apply x ht he v
      _ = _ := Pt.frame_pde j hx _
  rw [matrix_mvfderiv_mul_apply (𝓡 3)
    (f := fun _ : Complement Ks => (g : Matrix2))
    (h := fun y => (Pt.frame j (e y) : Matrix2)) v mdifferentiableAt_const hcomp,
    mvfderiv_const, zero_apply, zero_mul, zero_add]
  rw [hchain, hA x v, framedPullback_apply]
  change (g : Matrix2) * (-(Pt.A.form (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) *
    (Pt.frame j (e x) : Matrix2))) =
    -(((g : Matrix2) * Pt.A.form (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) * (g⁻¹ : SU2)) *
      ((g : Matrix2) * (Pt.frame j (e x) : Matrix2)))
  rw [mul_neg]
  congr 1
  have hg : ((g⁻¹ : SU2) : Matrix2) * (g : Matrix2) = 1 := by
    change ((g⁻¹ * g : SU2) : Matrix2) = 1
    simp
  simp only [mul_assoc, ← mul_assoc ((g⁻¹ : SU2) : Matrix2) (g : Matrix2), hg, one_mul]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_GENERIC_PDE_END_NOT_PASS")
  Lean.logInfo "GERM_GENERIC_PDE_END_NOT_PASS"

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_COEFFICIENT_BEGIN_NOT_PASS")
  Lean.logInfo "GERM_COEFFICIENT_BEGIN_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in

private theorem generic_coefficient_germ :
    ∀ {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
      (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
      (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt)
      (hA : ∀ (x : Complement Ks) (v : TangentSpace (𝓡 3) x),
        Ps.A.form x v = (framedPullback e g Pt.A).form x v)
      (i : Complement Ks) (j : Complement Kt) {x : Complement Ks}
      (hx : x ∈ Ps.cover.baseSet i ∩ e ⁻¹' Pt.cover.baseSet j),
      (mixedCoefficient e g Ps Pt i j) =ᶠ[𝓝 x] (fun _ => mixedCoefficient e g Ps Pt i j x) := by
  intro Ks Kt bs bt e g Ps Pt hA i j x hx
  let S := Ps.cover.baseSet i ∩ e ⁻¹' Pt.cover.baseSet j
  have hS : IsOpen S := (Ps.cover.isOpen_baseSet i).inter
    ((Pt.cover.isOpen_baseSet j).preimage e.toHomeomorph.continuous)
  have hc := parallelFrameChange_locallyConstant (E := ComplementCoordinates)
    Ps.A.form (Ps.frame i) (fun y => g * Pt.frame j (e y)) hS
    (fun y hy => Ps.frame_mdifferentiable i hy.1)
    (fun y hy => generic_pulledFrame_mdifferentiable e g Pt j y hy.2)
    (fun y hy => Ps.frame_pde i hy.1)
    (fun y hy => generic_pulledFrame_pde e g Ps Pt hA j y hy.2)
  have hh := (eventually_nhds_subtype_iff S (⟨x,hx⟩ : S)
    (fun y => mixedCoefficient e g Ps Pt i j y = mixedCoefficient e g Ps Pt i j x)).mp
    (by simpa only [parallelFrameChange, mixedCoefficient, mul_inv_rev, mul_assoc]
      using hc.eventually_eq (⟨x,hx⟩ : S))
  change ∀ᶠ y in 𝓝 x, mixedCoefficient e g Ps Pt i j y = mixedCoefficient e g Ps Pt i j x
  rw [hS.nhdsWithin_eq hx] at hh
  exact hh

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_COEFFICIENT_END_NOT_PASS")
  Lean.logInfo "GERM_COEFFICIENT_END_NOT_PASS"

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_OFFSET_DIFF_BEGIN_NOT_PASS")
  Lean.logInfo "GERM_OFFSET_DIFF_BEGIN_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem generic_offset_mdifferentiable
    {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt)
    (hA : ∀ (x : Complement Ks) (v : TangentSpace (𝓡 3) x),
      Ps.A.form x v = (framedPullback e g Pt.A).form x v)
    (i : Complement Ks) (j : Complement Kt) (y : Complement Ks)
    (hy : y ∈ Ps.cover.baseSet i ∩ e ⁻¹' Pt.cover.baseSet j) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) (mixedOffset e g Ps Pt i j) y := by
  have hq := (Ps.q_smooth i hy.1).mdifferentiableAt (by simp)
  have ht := (Pt.q_smooth j hy.2).mdifferentiableAt (by simp)
  have he := e.contMDiff.mdifferentiable (by simp) y
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2)
      (fun z => adjointLinear (mixedCoefficient e g Ps Pt i j y) (Ps.q i z) - Pt.q j (e z)) y := by
    exact ((adjointLinear (mixedCoefficient e g Ps Pt i j y)).toContinuousLinearMap.differentiableAt.mdifferentiableAt.comp y hq).sub
      (ht.comp y he)
  apply hc.congr_of_eventuallyEq
  filter_upwards [generic_coefficient_germ e g Ps Pt hA i j hy] with z hz
  simp only [mixedOffset, hz]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_OFFSET_DIFF_END_NOT_PASS")
  Lean.logInfo "GERM_OFFSET_DIFF_END_NOT_PASS"

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_CONSTANT_DIFF_RULE_BEGIN_NOT_PASS")
  Lean.logInfo "GERM_CONSTANT_DIFF_RULE_BEGIN_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem constant_difference_mvfderiv
    {Ks Kt : Representative}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt)
    (L : su2 →L[ℝ] su2) (u : Complement Ks → su2) (f : Complement Kt → su2)
    (y : Complement Ks)
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) u y)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) f (e y))
    (v : TangentSpace (𝓡 3) y) :
    mvfderiv (𝓡 3) (fun z => L (u z) - f (e z)) y v =
      L (mvfderiv (𝓡 3) u y v) -
        mvfderiv (𝓡 3) f (e y) (mfderiv (𝓡 3) (𝓡 3) e y v) := by
  have he := e.contMDiff.mdifferentiable (by simp) y
  have hl : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) (fun z => L (u z)) y :=
    L.differentiableAt.mdifferentiableAt.comp y hu
  have hr : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) (fun z => f (e z)) y := hf.comp y he
  have hsub : mvfderiv (𝓡 3) (fun z => L (u z) - f (e z)) y =
      mvfderiv (𝓡 3) (fun z => L (u z)) y -
        mvfderiv (𝓡 3) (fun z => f (e z)) y := by
    exact mvfderiv_fun_sub hl hr
  have hclm : mvfderiv (𝓡 3) (fun z => L (u z)) y =
      L.comp (mvfderiv (𝓡 3) u y) := by
    exact clm_mvfderiv_comp (𝓡 3) L hu
  have hchain : mvfderiv (𝓡 3) (fun z => f (e z)) y v =
      mvfderiv (𝓡 3) f (e y) (mfderiv (𝓡 3) (𝓡 3) e y v) := by
    exact mvfderiv_comp_apply y hf he v
  rw [hsub, hclm, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, hchain]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_CONSTANT_DIFF_RULE_END_NOT_PASS")
  Lean.logInfo "GERM_CONSTANT_DIFF_RULE_END_NOT_PASS"

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_OFFSET_ZERO_BEGIN_NOT_PASS")
  Lean.logInfo "GERM_OFFSET_ZERO_BEGIN_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem generic_offset_mvfderiv_zero
    {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt)
    (hA : ∀ (x : Complement Ks) (v : TangentSpace (𝓡 3) x),
      Ps.A.form x v = (framedPullback e g Pt.A).form x v)
    (hPB : ∀ (x : Complement Ks) (v : TangentSpace (𝓡 3) x),
      Ps.B.val x v = adjointLinear g (Pt.B.val (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)))
    (i : Complement Ks) (j : Complement Kt) (y : Complement Ks)
    (hy : y ∈ Ps.cover.baseSet i ∩ e ⁻¹' Pt.cover.baseSet j) :
    mvfderiv (𝓡 3) (mixedOffset e g Ps Pt i j) y = 0 := by
  have hq := (Ps.q_smooth i hy.1).mdifferentiableAt (by simp)
  have ht := (Pt.q_smooth j hy.2).mdifferentiableAt (by simp)
  have he := e.contMDiff.mdifferentiable (by simp) y
  have hc : (mixedOffset e g Ps Pt i j) =ᶠ[𝓝 y]
      (fun z => adjointLinear (mixedCoefficient e g Ps Pt i j y) (Ps.q i z) - Pt.q j (e z)) := by
    filter_upwards [generic_coefficient_germ e g Ps Pt hA i j hy] with z hz
    simp only [mixedOffset, hz]
  rw [mvfderiv_eq_of_eventuallyEq (𝓡 3) hc]
  apply ContinuousLinearMap.ext
  intro v
  have hd := constant_difference_mvfderiv e
    (adjointLinear (mixedCoefficient e g Ps Pt i j y)).toContinuousLinearMap
    (Ps.q i) (Pt.q j) y hq ht v
  change mvfderiv (𝓡 3)
    (fun z => (adjointLinear (mixedCoefficient e g Ps Pt i j y)).toContinuousLinearMap
      (Ps.q i z) - Pt.q j (e z)) y v = 0
  rw [hd]
  rw [Ps.q_derivative i hy.1 v,
    Pt.q_derivative j hy.2 (mfderiv (𝓡 3) (𝓡 3) e y v), hPB y v]
  change adjointLinear (mixedCoefficient e g Ps Pt i j y)
    (adjointLinear (Ps.frame i y)⁻¹
      (adjointLinear g (Pt.B.val (e y) (mfderiv (𝓡 3) (𝓡 3) e y v)))) -
    adjointLinear (Pt.frame j (e y))⁻¹
      (Pt.B.val (e y) (mfderiv (𝓡 3) (𝓡 3) e y v)) = 0
  simp only [mixedCoefficient, adjointLinear_mul, Module.End.mul_apply,
    adjointLinear_apply_inv_cancel, adjointLinear_inv_apply_cancel,
    zero_apply, sub_self]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_OFFSET_ZERO_END_NOT_PASS")
  Lean.logInfo "GERM_OFFSET_ZERO_END_NOT_PASS"

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_OFFSET_BEGIN_NOT_PASS")
  Lean.logInfo "GERM_OFFSET_BEGIN_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in

private theorem generic_offset_germ :
    ∀ {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
      (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
      (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt)
      (hA : ∀ (x : Complement Ks) (v : TangentSpace (𝓡 3) x),
        Ps.A.form x v = (framedPullback e g Pt.A).form x v)
      (hPB : ∀ (x : Complement Ks) (v : TangentSpace (𝓡 3) x),
        Ps.B.val x v = adjointLinear g (Pt.B.val (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)))
      (i : Complement Ks) (j : Complement Kt) {x : Complement Ks}
      (hx : x ∈ Ps.cover.baseSet i ∩ e ⁻¹' Pt.cover.baseSet j),
      (mixedOffset e g Ps Pt i j) =ᶠ[𝓝 x] (fun _ => mixedOffset e g Ps Pt i j x) := by
  intro Ks Kt bs bt e g Ps Pt hA hPB i j x hx
  let S := Ps.cover.baseSet i ∩ e ⁻¹' Pt.cover.baseSet j
  have hS : IsOpen S := (Ps.cover.isOpen_baseSet i).inter
    ((Pt.cover.isOpen_baseSet j).preimage e.toHomeomorph.continuous)
  have hdiff (y : Complement Ks) (hy : y ∈ S) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) (mixedOffset e g Ps Pt i j) y :=
    generic_offset_mdifferentiable e g Ps Pt hA i j y hy
  have hzero (y : Complement Ks) (hy : y ∈ S) :
      mvfderiv (𝓡 3) (mixedOffset e g Ps Pt i j) y = 0 :=
    generic_offset_mvfderiv_zero e g Ps Pt hA hPB i j y hy
  have hc := locallyConstant_on_of_mvfderiv_zero hS (mixedOffset e g Ps Pt i j) hdiff hzero
  have hh := (eventually_nhds_subtype_iff S (⟨x,hx⟩ : S)
    (fun y => mixedOffset e g Ps Pt i j y = mixedOffset e g Ps Pt i j x)).mp
    (hc.eventually_eq (⟨x,hx⟩ : S))
  change ∀ᶠ y in 𝓝 x, mixedOffset e g Ps Pt i j y = mixedOffset e g Ps Pt i j x
  rw [hS.nhdsWithin_eq hx] at hh
  exact hh

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_OFFSET_END_NOT_PASS")
  Lean.logInfo "GERM_OFFSET_END_NOT_PASS"

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_ACTUAL_0_BEGIN_NOT_PASS")
  Lean.logInfo "GERM_ACTUAL_0_BEGIN_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in
theorem actual_mixedCoefficient_germ :
    ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
      (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
      (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x)
      (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2)
      (BS : complementOriginalClosedOneForms (sourceRep m)
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2)
      (i : Complement (sourceRep m)) (j : Complement (targetRep m)) {x : Complement (sourceRep m)}
      (hx : x ∈ (sourceData m hm A hflat pS BS).cover.baseSet i ∩
        (fixedMap m hm) ⁻¹' (targetData m hm A hflat pT BT).cover.baseSet j),
      (mixedCoefficient (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl
        (sourceData m hm A hflat pS BS) (targetData m hm A hflat pT BT) i j) =ᶠ[𝓝 x]
      (fun _ => mixedCoefficient (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl
        (sourceData m hm A hflat pS BS) (targetData m hm A hflat pT BT) i j x) := by
  intro m hm A hflat pT pS BT BS i j x hx
  exact generic_coefficient_germ (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl
    (sourceData m hm A hflat pS BS) (targetData m hm A hflat pT BT)
    (by intro y v; rfl) i j hx

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_ACTUAL_0_END_NOT_PASS")
  Lean.logInfo "GERM_ACTUAL_0_END_NOT_PASS"

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_ACTUAL_1_BEGIN_NOT_PASS")
  Lean.logInfo "GERM_ACTUAL_1_BEGIN_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in
theorem actual_mixedOffset_germ :
    ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
      (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
      (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x)
      (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2)
      (BS : complementOriginalClosedOneForms (sourceRep m)
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2)
      (hPB : ∀ (x : Complement (sourceRep m)) (v : TangentSpace (𝓡 3) x),
        BS.val x v = adjointLinear SourceExistingFamilyTransport.sourceWeyl
          (BT.val (fixedMap m hm x) (mfderiv (𝓡 3) (𝓡 3) (fixedMap m hm) x v)))
      (i : Complement (sourceRep m)) (j : Complement (targetRep m)) {x : Complement (sourceRep m)}
      (hx : x ∈ (sourceData m hm A hflat pS BS).cover.baseSet i ∩
        (fixedMap m hm) ⁻¹' (targetData m hm A hflat pT BT).cover.baseSet j),
      (mixedOffset (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl
        (sourceData m hm A hflat pS BS) (targetData m hm A hflat pT BT) i j) =ᶠ[𝓝 x]
      (fun _ => mixedOffset (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl
        (sourceData m hm A hflat pS BS) (targetData m hm A hflat pT BT) i j x) := by
  intro m hm A hflat pT pS BT BS hPB i j x hx
  exact generic_offset_germ (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl
    (sourceData m hm A hflat pS BS) (targetData m hm A hflat pT BT)
    (by intro y v; rfl) hPB i j hx

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_ACTUAL_1_END_NOT_PASS")
  Lean.logInfo "GERM_ACTUAL_1_END_NOT_PASS"


-- Full function-type ascriptions for actual Data; none are expected Prop contracts.

set_option maxHeartbeats 200000 in
#check (PrimitiveData.rho : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b),
  FundamentalGroup (Complement K) b →* SU2)

set_option maxHeartbeats 200000 in
#check (PrimitiveData.cover : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b),
  SimplyConnectedOpenCover (Complement K) (Complement K))

set_option maxHeartbeats 200000 in
#check (PrimitiveData.linearCore : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b),
  VectorBundleCore ℝ (Complement K) su2 (Complement K))

set_option maxHeartbeats 200000 in
#check (PrimitiveData.alpha : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b),
  complementClosedOneForms K b P.paths P.rho)

set_option maxHeartbeats 200000 in
#check (PrimitiveData.q : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b),
  Complement K → Complement K → su2)

set_option maxHeartbeats 200000 in
#check (PrimitiveData.core : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b),
  FiberBundleCore (Complement K) (Complement K) (DiscretePrimitiveFiber su2))

set_option maxHeartbeats 200000 in
#check (PrimitiveData.frame : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b),
  Complement K → Complement K → SU2)

set_option maxHeartbeats 200000 in
#check (PrimitiveData.baseFrame : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b), SU2)

set_option maxHeartbeats 200000 in
#check (PrimitiveData.monodromy : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b)
  {x y : Complement K}, Path.Homotopic.Quotient x y → su2 → su2)

set_option maxHeartbeats 200000 in
#check (PrimitiveData.basedMonodromy : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b),
  FundamentalGroup (Complement K) b → su2 → su2)

set_option maxHeartbeats 200000 in
#check (PrimitiveData.zeta : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b),
  groupCohomology.cocycles₁ (adjointRep P.rho))

set_option maxHeartbeats 200000 in
#check (PrimitiveData.physical : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b),
  P.core.TotalSpace → su2)

set_option maxHeartbeats 200000 in
#check (sourceData : ∀ (m : ℕ) (hm : 2 ≤ m)
  (A : ChernSimonsFunctional.SmoothForm (targetRep m))
  (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
  (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x)
  (BS : complementOriginalClosedOneForms (sourceRep m)
    (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
    (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2),
  PrimitiveData (sourceRep m) (sourceBasepoint m))

set_option maxHeartbeats 200000 in
#check (targetData : ∀ (m : ℕ) (hm : 2 ≤ m)
  (A : ChernSimonsFunctional.SmoothForm (targetRep m))
  (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
  (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
  (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2),
  PrimitiveData (targetRep m) (targetBasepoint m))

set_option maxHeartbeats 200000 in
#check (mixedCoefficient : ∀ {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
  (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
  (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt),
  Complement Ks → Complement Kt → Complement Ks → SU2)

set_option maxHeartbeats 200000 in
#check (mixedOffset : ∀ {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
  (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
  (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt),
  Complement Ks → Complement Kt → Complement Ks → su2)


end KnotHolonomy.ProofExecution20261021.SourceOriginalPrimitiveGermTransport
-- Preserve the same original instances for later appended whole checks.
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance]
  KnotHolonomy.ProofExecution20261021.SourceOriginalPrimitiveGermTransport.originalDeRhamAdjointModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveGermTransport.LAST.txt" "GERM_SOURCE_EOF_NOT_PASS")
  Lean.logInfo "GERM_SOURCE_EOF_NOT_PASS"

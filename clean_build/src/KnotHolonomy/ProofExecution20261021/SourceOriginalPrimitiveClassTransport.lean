import KnotHolonomy.ProofExecution20261021.SourceOriginalPrimitiveGermTransport

/-! Draft implementation of the original class/compact endpoints at the fixed F/W.
Uses exactly the public four-field PrimitiveData and its actual source/target Data.
New helper proofs are implemented here; no private germ method or private record
identification is used. This draft has not run Lean; Root gate/registration precede Native. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
set_option Elab.async false
open Set Function Filter Topology Manifold Bundle FiberBundle unitInterval
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open ManifoldConnections GaugeGeometry RepresentationDeformation FlatCorrespondence
open KnotHolonomy.ProofExecution20261021
open SourceNativePullbackNaturality SourceCanonicalHolonomyReadback SourceAdjointH1Transport
open SourceOriginalPrimitiveGermTransport

namespace KnotHolonomy.ProofExecution20261021.SourceOriginalPrimitiveClassTransport
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
local instance originalDeRhamAdjointModule : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CLASS_START_NOT_PASS")
  Lean.logInfo "CLASS_START_NOT_PASS"

local instance complementLPC (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

-- The existing Quotient.equiv inverse mapQ computation, with opaque modules.
private theorem quotient_equiv_symm_mkQ {X Y : Type}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (S : Submodule ℝ X) (T : Submodule ℝ Y) (f : X ≃ₗ[ℝ] Y)
    (hf : S.map f.toLinearMap = T) (v : Y) :
    (Submodule.Quotient.equiv S T f hf).symm (T.mkQ v) = S.mkQ (f.symm v) := rfl

section ParentReadbacks
variable {K : Representative} {b : Complement K} (P : PrimitiveData K b)

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP0_TRANSITION_BEGIN_NOT_PASS")
  Lean.logInfo "CP0_TRANSITION_BEGIN_NOT_PASS"

private theorem frame_transition (i j : Complement K) (x : Complement K) :
    representationTransition P.cover P.paths P.rho i j x =
      (P.frame j x)⁻¹ * P.frame i x :=
  transportedLocalFrame_representationTransition _ _ _ _ _ _ _ i j x

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP0_TRANSITION_END_NOT_PASS")
  Lean.logInfo "CP0_TRANSITION_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP0_BASE_BEGIN_NOT_PASS")
  Lean.logInfo "CP0_BASE_BEGIN_NOT_PASS"

private theorem frame_base_normalization :
    P.frame (P.cover.indexAt b) b * P.baseFrame = 1 := by
  simpa only [PrimitiveData.frame, PrimitiveData.baseFrame, PrimitiveData.rho, complementFlatHolonomy, reconstructedPrincipalValue] using
    (reconstructedPrincipalValue_baseFrame
      (complementParallelCover K P.A.form P.A.mem_su2 P.A.smooth P.flat)
      P.A.form (complementParallelFrame K P.A.form P.A.mem_su2 P.A.smooth P.flat)
      (complementParallelFrame_mdifferentiableAt K P.A.form P.A.mem_su2 P.A.smooth P.flat)
      (complementParallelFrame_mvfderiv K P.A.form P.A.mem_su2 P.A.smooth P.flat)
      P.cover P.paths)

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP0_BASE_END_NOT_PASS")
  Lean.logInfo "CP0_BASE_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP0_TRANSPORT_BEGIN_NOT_PASS")
  Lean.logInfo "CP0_TRANSPORT_BEGIN_NOT_PASS"

private theorem frame_transport {x y : Complement K}
    (gamma : Path.Homotopic.Quotient x y) :
    P.frame (P.cover.indexAt y) y *
      representationTransport P.rho (bundlePathFrame P.cover P.paths) gamma =
      complementFlatTransport K P.A.form P.A.mem_su2 P.A.smooth P.flat gamma *
        P.frame (P.cover.indexAt x) x := by
  simpa only [PrimitiveData.frame, PrimitiveData.rho, complementFlatHolonomy, complementFlatTransport, reconstructedPrincipalValue, bundleCarry, mul_one] using
    (reconstructedPrincipalValue_bundleCarry
      (complementParallelCover K P.A.form P.A.mem_su2 P.A.smooth P.flat)
      P.A.form (complementParallelFrame K P.A.form P.A.mem_su2 P.A.smooth P.flat)
      (complementParallelFrame_mdifferentiableAt K P.A.form P.A.mem_su2 P.A.smooth P.flat)
      (complementParallelFrame_mvfderiv K P.A.form P.A.mem_su2 P.A.smooth P.flat)
      P.cover P.paths gamma (1 : SU2))

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP0_TRANSPORT_END_NOT_PASS")
  Lean.logInfo "CP0_TRANSPORT_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP0_PHYSICAL_BEGIN_NOT_PASS")
  Lean.logInfo "CP0_PHYSICAL_BEGIN_NOT_PASS"

private theorem physical_local (i : Complement K) (z : P.core.TotalSpace) :
    P.physical z = adjointLinear (P.frame i z.proj)
      (P.q i z.proj + (P.core.localTriv i z).2.value) := by
  change adjointLinear (P.frame (P.cover.indexAt z.proj) z.proj)
    (P.q (P.cover.indexAt z.proj) z.proj + discreteBundleValue P.core z) =
      adjointLinear (P.frame i z.proj)
        (P.q i z.proj +
          (adjointLinear (representationTransition P.cover P.paths P.rho
            (P.cover.indexAt z.proj) i z.proj) (discreteBundleValue P.core z) -
            (P.q i z.proj - adjointLinear (representationTransition P.cover P.paths P.rho
              (P.cover.indexAt z.proj) i z.proj) (P.q (P.cover.indexAt z.proj) z.proj))))
  have ha : ∀ (a c d : su2), a + (c - (a - d)) = d + c := by intros; abel
  rw [ha, ← map_add, ← Module.End.mul_apply, ← adjointLinear_mul,
    (frame_transition P), mul_inv_cancel_left]

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP0_PHYSICAL_END_NOT_PASS")
  Lean.logInfo "CP0_PHYSICAL_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP0_AFFINE_BEGIN_NOT_PASS")
  Lean.logInfo "CP0_AFFINE_BEGIN_NOT_PASS"

private theorem basedMonodromy_affine (gamma : FundamentalGroup (Complement K) b) (v : su2) :
    P.basedMonodromy gamma v = adjointLinear (P.rho gamma) v + P.zeta gamma := by
  dsimp only [PrimitiveData.basedMonodromy, PrimitiveData.zeta, PrimitiveData.cover,
    PrimitiveData.q, complementClosedFormCocycle]
  rw [primitiveMonodromyCocycle_apply]
  exact framedPrimitiveMonodromy_affine (complementSimplyConnectedOpenCover K) P.paths P.rho
    (fun i => complementPrimitiveFunction K b P.paths P.rho i P.alpha.val)
    (complementClosedOneForm_shift K b P.paths P.rho P.alpha) gamma v

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP0_AFFINE_END_NOT_PASS")
  Lean.logInfo "CP0_AFFINE_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP0_ORIGINAL_CLASS_BEGIN_NOT_PASS")
  Lean.logInfo "CP0_ORIGINAL_CLASS_BEGIN_NOT_PASS"

private theorem original_class_readback :
    complementOriginalDeRhamToGroupH1 K P.A.form P.A.mem_su2 P.A.smooth P.flat b P.paths
      ((complementOriginalExactOneForms K P.A.form P.A.mem_su2 P.A.smooth).mkQ P.B) =
      groupCohomology.H1π (adjointRep P.rho) P.zeta := by
  let e := complementNativeDeRhamReconstruction K P.A.form P.A.mem_su2 P.A.smooth P.flat b P.paths
  let alpha := P.alpha
  have hi : e.symm
      ((complementOriginalExactOneForms K P.A.form P.A.mem_su2 P.A.smooth).mkQ P.B) =
      (complementExactOneForms K b P.paths P.rho).mkQ alpha := by
    exact quotient_equiv_symm_mkQ
      (complementExactOneForms K b P.paths P.rho)
      (complementOriginalExactOneForms K P.A.form P.A.mem_su2 P.A.smooth)
      (complementClosedReconstruction K P.A.form P.A.mem_su2 P.A.smooth P.flat b P.paths)
      (complementClosedReconstruction_exact_map K P.A.form P.A.mem_su2 P.A.smooth P.flat b P.paths)
      P.B
  change complementDeRhamToGroupH1 K b P.paths P.rho
    (e.symm ((complementOriginalExactOneForms K P.A.form P.A.mem_su2 P.A.smooth).mkQ P.B)) =
      groupCohomology.H1π (adjointRep P.rho) P.zeta
  rw [hi, complementDeRhamToGroupH1_mk]
  rfl

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP0_ORIGINAL_CLASS_END_NOT_PASS")
  Lean.logInfo "CP0_ORIGINAL_CLASS_END_NOT_PASS"

end ParentReadbacks

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP1_PHI_DATA_BEGIN_NOT_PASS")
  Lean.logInfo "CP1_PHI_DATA_BEGIN_NOT_PASS"

def primitiveCoverMap {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt) (z : Ps.core.TotalSpace) : Pt.core.TotalSpace :=
  ⟨e z.proj, ⟨adjointLinear (Pt.frame (Pt.cover.indexAt (e z.proj)) (e z.proj))⁻¹
    (adjointLinear g⁻¹ (Ps.physical z)) - Pt.q (Pt.cover.indexAt (e z.proj)) (e z.proj)⟩⟩

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP1_PHI_DATA_END_NOT_PASS")
  Lean.logInfo "CP1_PHI_DATA_END_NOT_PASS"

def primitiveMapValue {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt) (x : Complement Ks) (v : su2) : su2 :=
  discreteBundleValue Pt.core (primitiveCoverMap e g Ps Pt (discreteFiberPoint Ps.core x v).val)

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP1_phi_DATA_END_NOT_PASS")
  Lean.logInfo "CP1_phi_DATA_END_NOT_PASS"

def basedPrimitiveMap (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
    (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
    (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x)
    (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2)
    (BS : complementOriginalClosedOneForms (sourceRep m)
      (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
      (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2)
    (v : su2) : su2 :=
  let Ps := sourceData m hm A hflat pS BS
  let Pt := targetData m hm A hflat pT BT
  adjointLinear Pt.baseFrame⁻¹
    (Pt.monodromy (Path.Homotopic.Quotient.mk (fixedJoiningPath m hm))
      (primitiveMapValue (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl Ps Pt
        (sourceBasepoint m) (adjointLinear Ps.baseFrame v)))

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP1_J_DATA_END_NOT_PASS")
  Lean.logInfo "CP1_J_DATA_END_NOT_PASS"

private theorem primitiveCoverMap_proj {Ks Kt : Representative}
    {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt) (z : Ps.core.TotalSpace) :
    (primitiveCoverMap e g Ps Pt z).proj = e z.proj := rfl


run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP1_PHYSICAL_BEGIN_NOT_PASS")
  Lean.logInfo "CP1_PHYSICAL_BEGIN_NOT_PASS"

private theorem primitiveCoverMap_physical {Ks Kt : Representative}
    {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt) (z : Ps.core.TotalSpace) :
    Pt.physical (primitiveCoverMap e g Ps Pt z) = adjointLinear g⁻¹ (Ps.physical z) := by
  change adjointLinear (Pt.frame (Pt.cover.indexAt (e z.proj)) (e z.proj))
    (Pt.q (Pt.cover.indexAt (e z.proj)) (e z.proj) +
      (adjointLinear (Pt.frame (Pt.cover.indexAt (e z.proj)) (e z.proj))⁻¹
        (adjointLinear g⁻¹ (Ps.physical z)) - Pt.q (Pt.cover.indexAt (e z.proj)) (e z.proj))) = _
  have hc (a c : su2) : a + (c - a) = c := by abel
  rw [hc, adjointLinear_apply_inv_cancel]

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP1_PHYSICAL_END_NOT_PASS")
  Lean.logInfo "CP1_PHYSICAL_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP1_LOCALTRIV_BEGIN_NOT_PASS")
  Lean.logInfo "CP1_LOCALTRIV_BEGIN_NOT_PASS"

private theorem primitiveCoverMap_localTriv :
    ∀ {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
      (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
      (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt)
      (i : Complement Ks) (j : Complement Kt) (z : Ps.core.TotalSpace),
      (Pt.core.localTriv j (primitiveCoverMap e g Ps Pt z)).2 =
        ⟨adjointLinear (mixedCoefficient e g Ps Pt i j z.proj)
          (Ps.core.localTriv i z).2.value + mixedOffset e g Ps Pt i j z.proj⟩ := by
  intro Ks Kt bs bt e g Ps Pt i j z
  apply DiscretePrimitiveFiber.ext
  have hv : adjointLinear (Pt.frame j (e z.proj))
      (Pt.q j (e z.proj) + (Pt.core.localTriv j (primitiveCoverMap e g Ps Pt z)).2.value) =
      adjointLinear g⁻¹ (adjointLinear (Ps.frame i z.proj)
        (Ps.q i z.proj + (Ps.core.localTriv i z).2.value)) := by
    calc
      _ = Pt.physical (primitiveCoverMap e g Ps Pt z) :=
        (physical_local Pt j (primitiveCoverMap e g Ps Pt z)).symm
      _ = adjointLinear g⁻¹ (Ps.physical z) := primitiveCoverMap_physical e g Ps Pt z
      _ = _ := congrArg (adjointLinear g⁻¹) (physical_local Ps i z)
  have hh := congrArg (adjointLinear (Pt.frame j (e z.proj))⁻¹) hv
  simp only [adjointLinear_inv_apply_cancel] at hh
  change _ = adjointLinear (mixedCoefficient e g Ps Pt i j z.proj)
      (Ps.core.localTriv i z).2.value +
    (adjointLinear (mixedCoefficient e g Ps Pt i j z.proj) (Ps.q i z.proj) - Pt.q j (e z.proj))
  have he : Pt.q j (e z.proj) + (Pt.core.localTriv j (primitiveCoverMap e g Ps Pt z)).2.value =
      adjointLinear (mixedCoefficient e g Ps Pt i j z.proj)
        (Ps.q i z.proj + (Ps.core.localTriv i z).2.value) := by
    simpa only [mixedCoefficient, adjointLinear_mul, Module.End.mul_apply] using hh
  rw [map_add] at he
  calc
    (Pt.core.localTriv j (primitiveCoverMap e g Ps Pt z)).2.value =
        (adjointLinear (mixedCoefficient e g Ps Pt i j z.proj) (Ps.q i z.proj) +
          adjointLinear (mixedCoefficient e g Ps Pt i j z.proj) (Ps.core.localTriv i z).2.value) -
            Pt.q j (e z.proj) := eq_sub_of_add_eq
              ((add_comm (Pt.core.localTriv j (primitiveCoverMap e g Ps Pt z)).2.value
                (Pt.q j (e z.proj))).trans he)
    _ = adjointLinear (mixedCoefficient e g Ps Pt i j z.proj) (Ps.core.localTriv i z).2.value +
        (adjointLinear (mixedCoefficient e g Ps Pt i j z.proj) (Ps.q i z.proj) -
          Pt.q j (e z.proj)) := by
      rw [add_comm (adjointLinear (mixedCoefficient e g Ps Pt i j z.proj) (Ps.q i z.proj))
        (adjointLinear (mixedCoefficient e g Ps Pt i j z.proj) (Ps.core.localTriv i z).2.value),
        add_sub_assoc]

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP1_LOCALTRIV_END_NOT_PASS")
  Lean.logInfo "CP1_LOCALTRIV_END_NOT_PASS"

private theorem primitiveMapValue_point {Ks Kt : Representative}
    {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt) (z : Ps.core.TotalSpace) :
    discreteBundleValue Pt.core (primitiveCoverMap e g Ps Pt z) =
      primitiveMapValue e g Ps Pt z.proj (discreteBundleValue Ps.core z) := by
  rcases z with ⟨x,c⟩
  cases c
  rfl

private theorem primitiveMapValue_difference {Ks Kt : Representative}
    {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt) (x : Complement Ks) (u v : su2) :
    primitiveMapValue e g Ps Pt x u - primitiveMapValue e g Ps Pt x v =
      adjointLinear (mixedCoefficient e g Ps Pt (Ps.cover.indexAt x) (Pt.cover.indexAt (e x)) x) (u-v) := by
  simp only [primitiveMapValue, primitiveCoverMap, PrimitiveData.physical, discreteBundleValue,
    discreteFiberPoint, mixedCoefficient, adjointLinear_mul, Module.End.mul_apply, map_add, map_sub]
  abel

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP1_DIFFERENCE_END_NOT_PASS")
  Lean.logInfo "CP1_DIFFERENCE_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP2_GENERIC_CONTINUITY_BEGIN_NOT_PASS")
  Lean.logInfo "CP2_GENERIC_CONTINUITY_BEGIN_NOT_PASS"

private theorem generic_primitiveCoverMap_continuous
    {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
    (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
    (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt)
    (hcoeff : ∀ (i : Complement Ks) (j : Complement Kt) {x : Complement Ks},
      x ∈ Ps.cover.baseSet i ∩ e ⁻¹' Pt.cover.baseSet j →
      (mixedCoefficient e g Ps Pt i j) =ᶠ[𝓝 x]
        (fun _ => mixedCoefficient e g Ps Pt i j x))
    (hoffset : ∀ (i : Complement Ks) (j : Complement Kt) {x : Complement Ks},
      x ∈ Ps.cover.baseSet i ∩ e ⁻¹' Pt.cover.baseSet j →
      (mixedOffset e g Ps Pt i j) =ᶠ[𝓝 x]
        (fun _ => mixedOffset e g Ps Pt i j x)) :
    Continuous (primitiveCoverMap e g Ps Pt) := by
  apply continuous_discreteCurve_of_local_germs Pt.core
  · exact e.toHomeomorph.continuous.comp Ps.core.continuous_proj
  · intro z j hj
    let i := Ps.cover.indexAt z.proj
    have hi : z.proj ∈ Ps.cover.baseSet i := Ps.cover.mem_baseSet_at z.proj
    have hp := Ps.core.continuous_proj.continuousAt (x := z)
    have hL := hp.eventually (hcoeff i j ⟨hi,hj⟩)
    have hb := hp.eventually (hoffset i j ⟨hi,hj⟩)
    have hc := discreteCurve_local_germ Ps.core (fun z => z) continuous_id z i hi
    filter_upwards [hL,hb,hc] with z' hzL hzb hzc
    rw [primitiveCoverMap_localTriv e g Ps Pt i j,
      primitiveCoverMap_localTriv e g Ps Pt i j, hzL,hzb,hzc]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP2_GENERIC_CONTINUITY_END_NOT_PASS")
  Lean.logInfo "CP2_GENERIC_CONTINUITY_END_NOT_PASS"

section ActualComparison
variable (m : ℕ) (hm : 2 ≤ m)
  (A : ChernSimonsFunctional.SmoothForm (targetRep m))
  (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
  (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
  (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x)
  (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2)
  (BS : complementOriginalClosedOneForms (sourceRep m)
    (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
    (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2)
local notation "Ps" => sourceData m hm A hflat pS BS
local notation "Pt" => targetData m hm A hflat pT BT
local notation "F" => fixedMap m hm
local notation "W" => SourceExistingFamilyTransport.sourceWeyl
local notation "Φ" => primitiveCoverMap F W Ps Pt
local notation "phi" => primitiveMapValue F W Ps Pt
local notation "Lij" => mixedCoefficient F W Ps Pt
local notation "bij" => mixedOffset F W Ps Pt
local notation "delta" => Path.Homotopic.Quotient.mk (fixedJoiningPath m hm)
local notation "D" => nativeTransport m hm A hflat
local notation "J" => basedPrimitiveMap m hm A hflat pT pS BT BS
variable (hPB : ∀ (x : Complement (sourceRep m)) (v : TangentSpace (𝓡 3) x),
  BS.val x v = adjointLinear SourceExistingFamilyTransport.sourceWeyl
    (BT.val (fixedMap m hm x) (mfderiv (𝓡 3) (𝓡 3) (fixedMap m hm) x v)))

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP2_PHI_CONTINUOUS_BEGIN_NOT_PASS")
  Lean.logInfo "CP2_PHI_CONTINUOUS_BEGIN_NOT_PASS"

include hPB in
private theorem primitiveCoverMap_continuous : Continuous Φ := by
  apply generic_primitiveCoverMap_continuous F W Ps Pt
  · intro i j x hx
    exact SourceOriginalPrimitiveGermTransport.actual_mixedCoefficient_germ
      m hm A hflat pT pS BT BS i j hx
  · intro i j x hx
    exact SourceOriginalPrimitiveGermTransport.actual_mixedOffset_germ
      m hm A hflat pT pS BT BS hPB i j hx

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP2_PHI_CONTINUOUS_END_NOT_PASS")
  Lean.logInfo "CP2_PHI_CONTINUOUS_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP3_LIFT_BEGIN_NOT_PASS")
  Lean.logInfo "CP3_LIFT_BEGIN_NOT_PASS"

include hPB in
private theorem primitiveCoverMap_lift {x y : Complement (sourceRep m)}
    (gamma : Path x y) (v : su2) :
    (fun t => Φ (discretePathLift (Ps).core gamma v t)) =
      discretePathLift (Pt).core (gamma.map (F).toHomeomorph.continuous) (phi x v) := by
  apply discretePathLift_unique (Pt).core (gamma.map (F).toHomeomorph.continuous) (phi x v)
  · exact (primitiveCoverMap_continuous m hm A hflat pT pS BT BS hPB).comp
      (discretePathLift (Ps).core gamma v).continuous
  · intro t
    rw [primitiveCoverMap_proj F W Ps Pt, discretePathLift_projection]
    rfl
  · rw [discretePathLift_zero]
    rfl

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP3_LIFT_END_NOT_PASS")
  Lean.logInfo "CP3_LIFT_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP3_QUOTIENT_BEGIN_NOT_PASS")
  Lean.logInfo "CP3_QUOTIENT_BEGIN_NOT_PASS"

include hPB in
private theorem primitiveMapValue_monodromy {x y : Complement (sourceRep m)}
    (gamma : Path.Homotopic.Quotient x y) (v : su2) :
    phi y ((Ps).monodromy gamma v) =
      (Pt).monodromy (gamma.map ⟨F,(F).toHomeomorph.continuous⟩) (phi x v) := by
  induction gamma using Path.Homotopic.Quotient.ind with
  | mk gamma =>
    have he := congrArg (discreteBundleValue (Pt).core)
      (congrFun (primitiveCoverMap_lift m hm A hflat pT pS BT BS hPB gamma v) 1)
    simpa only [PrimitiveData.monodromy, primitiveMonodromy, ← Path.Homotopic.Quotient.mk_map,
      discreteMonodromyValue_path, primitiveMapValue_point F W Ps Pt, discretePathLift_projection, Path.target]
      using he

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP3_QUOTIENT_END_NOT_PASS")
  Lean.logInfo "CP3_QUOTIENT_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP4_J_LINEAR_BEGIN_NOT_PASS")
  Lean.logInfo "CP4_J_LINEAR_BEGIN_NOT_PASS"

private theorem basedPrimitiveMap_linear (v : su2) :
    J v = adjointLinear (D).kappa⁻¹ v + J 0 := by
  have hs : (Ps).frame ((Ps).cover.indexAt (sourceBasepoint m)) (sourceBasepoint m) = (Ps).baseFrame⁻¹ :=
    mul_eq_one_iff_eq_inv.mp (frame_base_normalization Ps)
  have ht : (Pt).frame ((Pt).cover.indexAt (targetBasepoint m)) (targetBasepoint m) = (Pt).baseFrame⁻¹ :=
    mul_eq_one_iff_eq_inv.mp (frame_base_normalization Pt)
  have hp := frame_transport Pt delta
  have hp' := congrArg (fun h : SU2 =>
    ((Pt).frame ((Pt).cover.indexAt (targetBasepoint m)) (targetBasepoint m))⁻¹ * h) hp
  simp only [← mul_assoc, inv_mul_cancel, one_mul] at hp'
  rw [ht, inv_inv] at hp'
  have hg : (Pt).baseFrame⁻¹ * representationTransport (Pt).rho (bundlePathFrame (Pt).cover (Pt).paths) delta *
      (Lij ((Ps).cover.indexAt (sourceBasepoint m))
        ((Pt).cover.indexAt (F (sourceBasepoint m))) (sourceBasepoint m)) * (Ps).baseFrame = (D).kappa⁻¹ := by
    rw [hp', mixedCoefficient, hs]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, inv_mul_cancel, mul_one]
    change joiningTransport m hm A hflat * W⁻¹ =
      (canonicalReadbackFrame m hm A hflat * W)⁻¹
    simp only [canonicalReadbackFrame, mul_inv_rev, inv_inv, mul_assoc,
      inv_mul_cancel_left, mul_inv_cancel_left]
  have hd := primitiveMonodromy_difference_adjoint (Pt).cover (Pt).paths (Pt).rho (Pt).q
    (complementClosedOneForm_shift (targetRep m) (targetBasepoint m) (Pt).paths (Pt).rho (Pt).alpha)
    delta (phi (sourceBasepoint m) (adjointLinear (Ps).baseFrame v))
      (phi (sourceBasepoint m) (adjointLinear (Ps).baseFrame 0))
  have hdiff : J v - J 0 = adjointLinear (D).kappa⁻¹ v := by
    change adjointLinear (Pt).baseFrame⁻¹ (_ ) - adjointLinear (Pt).baseFrame⁻¹ (_) = _
    rw [← map_sub]
    change adjointLinear (Pt).baseFrame⁻¹
      ((Pt).monodromy delta (phi (sourceBasepoint m) (adjointLinear (Ps).baseFrame v)) -
       (Pt).monodromy delta (phi (sourceBasepoint m) (adjointLinear (Ps).baseFrame 0))) = _
    dsimp only [PrimitiveData.monodromy]
    rw [hd, primitiveMapValue_difference F W Ps Pt, map_zero, sub_zero]
    change (adjointLinear (Pt).baseFrame⁻¹ *
      adjointLinear (representationTransport (Pt).rho (bundlePathFrame (Pt).cover (Pt).paths) delta) *
        adjointLinear (Lij ((Ps).cover.indexAt (sourceBasepoint m))
          ((Pt).cover.indexAt (F (sourceBasepoint m))) (sourceBasepoint m)) *
            adjointLinear (Ps).baseFrame) v = _
    rw [← adjointLinear_mul, ← adjointLinear_mul, ← adjointLinear_mul, hg]
  exact sub_eq_iff_eq_add.mp hdiff

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP4_J_LINEAR_END_NOT_PASS")
  Lean.logInfo "CP4_J_LINEAR_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP4_DELTA_PATH_BEGIN_NOT_PASS")
  Lean.logInfo "CP4_DELTA_PATH_BEGIN_NOT_PASS"

private theorem target_based_delta (gamma : FundamentalGroup (Complement (sourceRep m)) (sourceBasepoint m))
    (v : su2) :
    (Pt).monodromy ((D).e gamma) ((Pt).monodromy delta v) =
      (Pt).monodromy delta
        ((Pt).monodromy ((FundamentalGroup.toPath gamma).map ⟨F,(F).toHomeomorph.continuous⟩) v) := by
  have hinv : (Pt).monodromy (delta).symm ((Pt).monodromy delta v) = v := by
    have h := discreteMonodromyValue_trans (Pt).core delta (delta).symm v
    simpa only [Path.Homotopic.Quotient.trans_symm, discreteMonodromyValue_refl,
      PrimitiveData.monodromy, primitiveMonodromy] using h.symm
  change (Pt).monodromy (FundamentalGroup.toPath (SourceMarkedFamilyAlignment.fixedBasedGroupEquiv m hm gamma))
    ((Pt).monodromy delta v) = _
  rw [fixedBasedGroupEquiv_toPath m hm gamma]
  change discreteMonodromyValue (Pt).core (((delta).symm.trans
    ((FundamentalGroup.toPath gamma).map ⟨F,(F).toHomeomorph.continuous⟩)).trans delta) ((Pt).monodromy delta v) = _
  rw [discreteMonodromyValue_trans, discreteMonodromyValue_trans]
  change (Pt).monodromy delta ((Pt).monodromy ((FundamentalGroup.toPath gamma).map ⟨F,(F).toHomeomorph.continuous⟩)
    ((Pt).monodromy (delta).symm ((Pt).monodromy delta v))) = _
  rw [hinv]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP4_DELTA_PATH_END_NOT_PASS")
  Lean.logInfo "CP4_DELTA_PATH_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP4_J_INTERTWINING_BEGIN_NOT_PASS")
  Lean.logInfo "CP4_J_INTERTWINING_BEGIN_NOT_PASS"

include hPB in
private theorem basedPrimitiveMap_intertwines
    (gamma : FundamentalGroup (Complement (sourceRep m)) (sourceBasepoint m)) (v : su2) :
    J ((Ps).basedMonodromy gamma v) = (Pt).basedMonodromy ((D).e gamma) (J v) := by
  change adjointLinear (Pt).baseFrame⁻¹
    ((Pt).monodromy delta (phi (sourceBasepoint m)
      (adjointLinear (Ps).baseFrame (adjointLinear (Ps).baseFrame⁻¹
        ((Ps).monodromy gamma (adjointLinear (Ps).baseFrame v)))))) =
    adjointLinear (Pt).baseFrame⁻¹ ((Pt).monodromy ((D).e gamma)
      (adjointLinear (Pt).baseFrame (adjointLinear (Pt).baseFrame⁻¹
        ((Pt).monodromy delta (phi (sourceBasepoint m) (adjointLinear (Ps).baseFrame v))))))
  rw [adjointLinear_apply_inv_cancel, adjointLinear_apply_inv_cancel,
    primitiveMapValue_monodromy m hm A hflat pT pS BT BS hPB,
    target_based_delta m hm A hflat pT BT]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP4_J_INTERTWINING_END_NOT_PASS")
  Lean.logInfo "CP4_J_INTERTWINING_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP4_ZERO_BEGIN_NOT_PASS")
  Lean.logInfo "CP4_ZERO_BEGIN_NOT_PASS"

include hPB in
private theorem actual_zero_evaluation
    (gamma : FundamentalGroup (Complement (sourceRep m)) (sourceBasepoint m)) :
    adjointLinear (D).kappa⁻¹ ((Ps).zeta gamma) + J 0 =
      adjointLinear ((D).rhoT ((D).e gamma)) (J 0) + (Pt).zeta ((D).e gamma) := by
  have he := basedPrimitiveMap_intertwines m hm A hflat pT pS BT BS hPB gamma 0
  rw [basedMonodromy_affine Ps, basedMonodromy_affine Pt, map_zero, zero_add,
    basedPrimitiveMap_linear] at he
  exact he

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP4_ZERO_END_NOT_PASS")
  Lean.logInfo "CP4_ZERO_END_NOT_PASS"

end ActualComparison

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_PLUS_BEGIN_NOT_PASS")
  Lean.logInfo "CP5_PLUS_BEGIN_NOT_PASS"

private theorem affine_zero_evaluation_plus
    {Gs Gt : Type} [Group Gs] [Group Gt]
    (D : Transport Gs Gt)
    (zetaS : groupCohomology.cocycles₁ (adjointRep (D).rhoS))
    (zetaT : groupCohomology.cocycles₁ (adjointRep (D).rhoT))
    (d : su2)
    (hzero : ∀ gamma : Gs,
      adjointLinear (D).kappa⁻¹ (zetaS gamma) + d =
        adjointLinear ((D).rhoT ((D).e gamma)) d + zetaT ((D).e gamma)) :
    zetaS = (D).cocycleEquiv zetaT +
      coboundaryCocycle (D).rhoS (adjointEquiv (D).kappa d) := by
  apply Subtype.ext
  funext gamma
  change zetaS gamma =
    adjointEquiv (D).kappa (zetaT ((D).e gamma)) +
      (adjointLinear ((D).rhoS gamma) (adjointEquiv (D).kappa d) -
        adjointEquiv (D).kappa d)
  have hgamma := hzero gamma
  change (adjointEquiv (D).kappa).symm (zetaS gamma) + d =
    adjointLinear ((D).rhoT ((D).e gamma)) d + zetaT ((D).e gamma) at hgamma
  have h := congrArg (adjointEquiv (D).kappa) hgamma
  simp only [map_add, LinearEquiv.apply_symm_apply] at h
  rw [(D).intertwining] at h
  calc
    zetaS gamma =
        (adjointLinear ((D).rhoS gamma) (adjointEquiv (D).kappa d) +
          adjointEquiv (D).kappa (zetaT ((D).e gamma))) -
            adjointEquiv (D).kappa d := eq_sub_of_add_eq h
    _ = adjointEquiv (D).kappa (zetaT ((D).e gamma)) +
        (adjointLinear ((D).rhoS gamma) (adjointEquiv (D).kappa d) -
          adjointEquiv (D).kappa d) := by abel

/- H1 sees the canonical transported class, while the literal cocycle retains
its actual translation coboundary. No d=0 normalization is used. -/

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_PLUS_END_NOT_PASS")
  Lean.logInfo "CP5_PLUS_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_H1_BEGIN_NOT_PASS")
  Lean.logInfo "CP5_H1_BEGIN_NOT_PASS"

private theorem affine_zero_evaluation_h1
    {Gs Gt : Type} [Group Gs] [Group Gt]
    (D : Transport Gs Gt)
    (zetaS : groupCohomology.cocycles₁ (adjointRep (D).rhoS))
    (zetaT : groupCohomology.cocycles₁ (adjointRep (D).rhoT))
    (d : su2)
    (hzero : ∀ gamma : Gs,
      adjointLinear (D).kappa⁻¹ (zetaS gamma) + d =
        adjointLinear ((D).rhoT ((D).e gamma)) d + zetaT ((D).e gamma)) :
    groupCohomology.H1π (adjointRep (D).rhoS) zetaS =
      (D).h1Equiv (groupCohomology.H1π (adjointRep (D).rhoT) zetaT) := by
  rw [affine_zero_evaluation_plus D zetaS zetaT d hzero, map_add,
    coboundaryCocycle_H1_zero, add_zero]
  exact ((D).h1Equiv_projection zetaT).symm


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_H1_END_NOT_PASS")
  Lean.logInfo "CP5_H1_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_SUPPORT_BEGIN_NOT_PASS")
  Lean.logInfo "CP5_SUPPORT_BEGIN_NOT_PASS"

private theorem originalPullback_hasCompactSupport {K L : Representative}
    (F : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)
    (BT : ComplementOriginalSmoothOneForms L)
    (BS : ComplementOriginalSmoothOneForms K)
    (hPB : ∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
      BS p v = adjointLinear SourceExistingFamilyTransport.sourceWeyl
        (BT (F p) (mfderiv (𝓡 3) (𝓡 3) F p v)))
    (hBT : HasCompactSupport
      (fun p => (show ComplementCoordinates →L[ℝ] su2 from BT p))) :
    HasCompactSupport
      (fun p => (show ComplementCoordinates →L[ℝ] su2 from BS p)) := by
  have hcomp : HasCompactSupport
      (fun p : Complement K => (show ComplementCoordinates →L[ℝ] su2 from BT (F p))) :=
    hBT.comp_isClosedEmbedding (F).toHomeomorph.isClosedEmbedding
  apply hcomp.mono
  intro p hp
  change BS p ≠ 0 at hp
  change BT (F p) ≠ 0
  intro hzero
  apply hp
  apply ContinuousLinearMap.ext
  intro v
  change BS p v = 0
  rw [hPB p v]
  have hz := congrArg (fun a : TangentSpace (𝓡 3) (F p) →L[ℝ] su2 =>
    a (mfderiv (𝓡 3) (𝓡 3) F p v)) hzero
  change BT (F p) (mfderiv (𝓡 3) (𝓡 3) F p v) = 0 at hz
  rw [hz, map_zero]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_SUPPORT_END_NOT_PASS")
  Lean.logInfo "CP5_SUPPORT_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_PUBLIC_CLASS_BEGIN_NOT_PASS")
  Lean.logInfo "CP5_PUBLIC_CLASS_BEGIN_NOT_PASS"

theorem actual_originalDeRham_class_naturality :
  ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
      (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
      (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x),
    let F := fixedMap m hm
    let AS := framedPullback F SourceExistingFamilyTransport.sourceWeyl A
    ∀ (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2)
      (BS : complementOriginalClosedOneForms (sourceRep m) AS.form AS.mem_su2),
    (∀ (x : Complement (sourceRep m)) (v : TangentSpace (𝓡 3) x),
      BS.val x v = adjointLinear SourceExistingFamilyTransport.sourceWeyl
        (BT.val (F x) (mfderiv (𝓡 3) (𝓡 3) F x v))) →
    complementOriginalDeRhamToGroupH1 (sourceRep m) AS.form AS.mem_su2 AS.smooth
      (framedPullback_flat F SourceExistingFamilyTransport.sourceWeyl A hflat)
      (sourceBasepoint m) pS
      ((complementOriginalExactOneForms (sourceRep m) AS.form AS.mem_su2 AS.smooth).mkQ BS) =
    (nativeH1Equiv m hm A hflat)
      (complementOriginalDeRhamToGroupH1 (targetRep m) A.form A.mem_su2 A.smooth hflat
        (targetBasepoint m) pT
        ((complementOriginalExactOneForms (targetRep m) A.form A.mem_su2 A.smooth).mkQ BT)) := by
  run_tac do
    liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_PUBLIC_CLASS_BODY_BEGIN_NOT_PASS")
    Lean.logInfo "CP5_PUBLIC_CLASS_BODY_BEGIN_NOT_PASS"
  intro m hm A hflat pT pS
  run_tac do
    liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_BODY_TOP_INTROS_END_NOT_PASS")
    Lean.logInfo "CP5_BODY_TOP_INTROS_END_NOT_PASS"
  dsimp only
  run_tac do
    liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_BODY_LETS_REDUCED_NOT_PASS")
    Lean.logInfo "CP5_BODY_LETS_REDUCED_NOT_PASS"
  intro BT BS hPB
  run_tac do
    liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_BODY_ALL_INTROS_END_NOT_PASS")
    Lean.logInfo "CP5_BODY_ALL_INTROS_END_NOT_PASS"
  let Ps := sourceData m hm A hflat pS BS
  let Pt := targetData m hm A hflat pT BT
  run_tac do
    liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_BODY_ACTUAL_DATA_LETS_END_NOT_PASS")
    Lean.logInfo "CP5_BODY_ACTUAL_DATA_LETS_END_NOT_PASS"
  have hs := original_class_readback Ps
  run_tac do
    liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_BODY_SOURCE_READBACK_END_NOT_PASS")
    Lean.logInfo "CP5_BODY_SOURCE_READBACK_END_NOT_PASS"
  have ht := original_class_readback Pt
  run_tac do
    liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_BODY_TARGET_READBACK_END_NOT_PASS")
    Lean.logInfo "CP5_BODY_TARGET_READBACK_END_NOT_PASS"
  have hmid : groupCohomology.H1π (adjointRep Ps.rho) Ps.zeta =
      (nativeH1Equiv m hm A hflat) (groupCohomology.H1π (adjointRep Pt.rho) Pt.zeta) := by
    exact affine_zero_evaluation_h1 (nativeTransport m hm A hflat) Ps.zeta Pt.zeta
      (basedPrimitiveMap m hm A hflat pT pS BT BS 0)
      (actual_zero_evaluation m hm A hflat pT pS BT BS hPB)
  run_tac do
    liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_BODY_MIDDLE_CLASS_END_NOT_PASS")
    Lean.logInfo "CP5_BODY_MIDDLE_CLASS_END_NOT_PASS"
  exact hs.trans (hmid.trans (congrArg (nativeH1Equiv m hm A hflat) ht.symm))

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_PUBLIC_CLASS_END_NOT_PASS")
  Lean.logInfo "CP5_PUBLIC_CLASS_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_PUBLIC_COMPACT_BEGIN_NOT_PASS")
  Lean.logInfo "CP5_PUBLIC_COMPACT_BEGIN_NOT_PASS"

theorem actual_compact_originalDeRham_class_naturality :
  ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
      (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
      (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x),
    let F := fixedMap m hm
    let AS := framedPullback F SourceExistingFamilyTransport.sourceWeyl A
    ∀ (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2)
      (BS : complementOriginalClosedOneForms (sourceRep m) AS.form AS.mem_su2),
    (∀ (x : Complement (sourceRep m)) (v : TangentSpace (𝓡 3) x),
      BS.val x v = adjointLinear SourceExistingFamilyTransport.sourceWeyl
        (BT.val (F x) (mfderiv (𝓡 3) (𝓡 3) F x v))) →
    HasCompactSupport (fun y => (show ComplementCoordinates →L[ℝ] su2 from BT.val y)) →
    HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from BS.val x)) ∧
    complementOriginalDeRhamToGroupH1 (sourceRep m) AS.form AS.mem_su2 AS.smooth
      (framedPullback_flat F SourceExistingFamilyTransport.sourceWeyl A hflat)
      (sourceBasepoint m) pS
      ((complementOriginalExactOneForms (sourceRep m) AS.form AS.mem_su2 AS.smooth).mkQ BS) =
    (nativeH1Equiv m hm A hflat)
      (complementOriginalDeRhamToGroupH1 (targetRep m) A.form A.mem_su2 A.smooth hflat
        (targetBasepoint m) pT
        ((complementOriginalExactOneForms (targetRep m) A.form A.mem_su2 A.smooth).mkQ BT)) := by
  intro m hm A hflat pT pS
  dsimp only
  intro BT BS hPB hcompact
  exact ⟨originalPullback_hasCompactSupport (fixedMap m hm) BT.val BS.val hPB hcompact,
    actual_originalDeRham_class_naturality m hm A hflat pT pS BT BS hPB⟩

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CP5_PUBLIC_COMPACT_END_NOT_PASS")
  Lean.logInfo "CP5_PUBLIC_COMPACT_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "DATA_FUNCTION_RFL_BEGIN_NOT_PASS")
  Lean.logInfo "DATA_FUNCTION_RFL_BEGIN_NOT_PASS"

private theorem primitiveCoverMap_function :
    ∀ {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
      (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
      (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt),
      primitiveCoverMap e g Ps Pt =
        (fun z : Ps.core.TotalSpace =>
          (⟨e z.proj, ⟨adjointLinear (Pt.frame (Pt.cover.indexAt (e z.proj)) (e z.proj))⁻¹
            (adjointLinear g⁻¹ (Ps.physical z)) - Pt.q (Pt.cover.indexAt (e z.proj)) (e z.proj)⟩⟩ : Pt.core.TotalSpace)) := by
  intro Ks Kt bs bt e g Ps Pt
  rfl

private theorem primitiveMapValue_function :
    ∀ {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
      (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
      (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt),
      primitiveMapValue e g Ps Pt =
        (fun (x : Complement Ks) (v : su2) => discreteBundleValue Pt.core
          (primitiveCoverMap e g Ps Pt (discreteFiberPoint Ps.core x v).val)) := by
  intro Ks Kt bs bt e g Ps Pt
  rfl

private theorem basedPrimitiveMap_function :
    ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
      (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
      (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x)
      (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2)
      (BS : complementOriginalClosedOneForms (sourceRep m)
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2),
      basedPrimitiveMap m hm A hflat pT pS BT BS =
        (fun v : su2 =>
          let Ps := sourceData m hm A hflat pS BS
          let Pt := targetData m hm A hflat pT BT
          adjointLinear Pt.baseFrame⁻¹
            (Pt.monodromy (Path.Homotopic.Quotient.mk (fixedJoiningPath m hm))
              (primitiveMapValue (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl Ps Pt
                (sourceBasepoint m) (adjointLinear Ps.baseFrame v)))) := by
  intro m hm A hflat pT pS BT BS
  rfl

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "DATA_FUNCTION_RFL_END_NOT_PASS")
  Lean.logInfo "DATA_FUNCTION_RFL_END_NOT_PASS"


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "ACTUAL_INPUTS_RFL_BEGIN_NOT_PASS")
  Lean.logInfo "ACTUAL_INPUTS_RFL_BEGIN_NOT_PASS"

private theorem actual_inputs_readback :
    ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
      (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
      (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x)
      (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2)
      (BS : complementOriginalClosedOneForms (sourceRep m)
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2),
      let AS := framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A
      let Ps := sourceData m hm A hflat pS BS
      let Pt := targetData m hm A hflat pT BT
      let D := nativeTransport m hm A hflat
      (Ps.A = AS) ∧ (Pt.A = A) ∧
      (Ps.flat = framedPullback_flat (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A hflat) ∧
      (Pt.flat = hflat) ∧ (Ps.paths = pS) ∧ (Pt.paths = pT) ∧
      (Ps.B = BS) ∧ (Pt.B = BT) ∧ (Ps.rho = D.rhoS) ∧ (Pt.rho = D.rhoT) ∧
      (nativeH1Equiv m hm A hflat = D.h1Equiv) := by
  intro m hm A hflat pT pS BT BS
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "ACTUAL_INPUTS_RFL_END_NOT_PASS")
  Lean.logInfo "ACTUAL_INPUTS_RFL_END_NOT_PASS"


end KnotHolonomy.ProofExecution20261021.SourceOriginalPrimitiveClassTransport

-- Same local instances for full typed readbacks after the namespace boundary.
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance]
  KnotHolonomy.ProofExecution20261021.SourceOriginalPrimitiveClassTransport.originalDeRhamAdjointModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
open KnotHolonomy.ProofExecution20261021.SourceOriginalPrimitiveClassTransport

#check (primitiveCoverMap : ∀ {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
  (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
  (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt), Ps.core.TotalSpace → Pt.core.TotalSpace)

#check (primitiveMapValue : ∀ {Ks Kt : Representative} {bs : Complement Ks} {bt : Complement Kt}
  (e : Complement Ks ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement Kt) (g : SU2)
  (Ps : PrimitiveData Ks bs) (Pt : PrimitiveData Kt bt), Complement Ks → su2 → su2)

#check (basedPrimitiveMap : ∀ (m : ℕ) (hm : 2 ≤ m)
  (A : ChernSimonsFunctional.SmoothForm (targetRep m))
  (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
  (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
  (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x)
  (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2)
  (BS : complementOriginalClosedOneForms (sourceRep m)
    (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
    (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2), su2 → su2)

-- Existing closed02 supplier: direct whole typed parent readback, no proof reimplementation.
#check (SourceOriginalClosedPullback.actual_original_pullback_closed_exists :
  ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2),
    let F := fixedMap m hm
    let AS := framedPullback F SourceExistingFamilyTransport.sourceWeyl A
    ∃ BS : complementOriginalClosedOneForms (sourceRep m) AS.form AS.mem_su2,
      ∀ (x : Complement (sourceRep m)) (v : TangentSpace (𝓡 3) x),
        BS.val x v = adjointLinear SourceExistingFamilyTransport.sourceWeyl
          (BT.val (F x) (mfderiv (𝓡 3) (𝓡 3) F x v)))

-- Full imported function types, fixed actual Data rather than Prop expectations.
#check (PrimitiveData.rho : ∀ {K : Representative} {b : Complement K} (P : PrimitiveData K b),
  FundamentalGroup (Complement K) b →* SU2)

#check (sourceData : ∀ (m : ℕ) (hm : 2 ≤ m)
  (A : ChernSimonsFunctional.SmoothForm (targetRep m))
  (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
  (pS : (x : Complement (sourceRep m)) → Path.Homotopic.Quotient (sourceBasepoint m) x)
  (BS : complementOriginalClosedOneForms (sourceRep m)
    (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
    (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2),
  PrimitiveData (sourceRep m) (sourceBasepoint m))

#check (targetData : ∀ (m : ℕ) (hm : 2 ≤ m)
  (A : ChernSimonsFunctional.SmoothForm (targetRep m))
  (hflat : ∀ y, complementCurvature (targetRep m) A.form y = 0)
  (pT : (y : Complement (targetRep m)) → Path.Homotopic.Quotient (targetBasepoint m) y)
  (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2),
  PrimitiveData (targetRep m) (targetBasepoint m))

#check (nativeTransport : ∀ (m : ℕ) (hm : 2 ≤ m)
  (A : ChernSimonsFunctional.SmoothForm (targetRep m))
  (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0),
  Transport (KnotHolonomy.Family.KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m))
    (KnotHolonomy.Family.KnotExteriorPeripheralLoops.ComplementGroup (targetRep m)))

#check (nativeH1Equiv : ∀ (m : ℕ) (hm : 2 ≤ m)
  (A : ChernSimonsFunctional.SmoothForm (targetRep m))
  (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0),
  groupCohomology.H1 (adjointRep (nativeTargetRepresentation m hm A hflat)) ≃ₗ[ℝ]
    groupCohomology.H1 (adjointRep (nativeSourceRepresentation m hm A hflat)))

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPrimitiveClassTransport.LAST.txt" "CLASS_SOURCE_EOF_NOT_PASS")
  Lean.logInfo "CLASS_SOURCE_EOF_NOT_PASS"


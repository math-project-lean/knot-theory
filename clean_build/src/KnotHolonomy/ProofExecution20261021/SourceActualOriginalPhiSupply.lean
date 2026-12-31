import KnotHolonomy.ProofExecution20261021.SourceActualBaselineCompactGaugeR2
import KnotHolonomy.ProofExecution20261021.SourcePrivateGenericAPI
import KnotHolonomy.ProofExecution20261021.SourceOriginalPhiConstructorAPI
import KnotHolonomy.ProofExecution20261021.SourceOriginalPrimitiveClassTransport
import KnotHolonomy.ProofExecution20261021.SourceNormalizedBNativeConsumers
import KnotHolonomy.ProofExecution20261021.Task0608OriginalCompactL2Representatives
import KnotHolonomy.ProofExecution20261021.SourceActualOriginalPhiBaselineBinding

/- Source-only exact endpoint consumer. P7 R2 is not yet a strict PASS parent.
   No registration, copied intake, Native or original-parent replay here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry SphereIntegration FlatCorrespondence
open RepresentationDeformation SingularAnalysis SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention
open BirthMeridionalDeRham BirthOriginalCompactPhysicalCore BirthMeridionalCohomology
open BirthMeridionalRestriction CanonicalCollarMeridian
open KnotHolonomy.ProofContracts20261013.ConeSpatial
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261021
open Task0608KernelClasses Task0608OriginalKernelNativeInput Task0608OriginalScalarProjection
open Task0608OriginalScalarGraph Task0608KernelPhi
open SourceNativeNormalAngle SourceNativeClockLog SourceClockBetaPrimitive
open scoped BigOperators ENNReal NNReal Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

namespace KnotHolonomy.ProofExecution20261021.SourceActualOriginalPhiSupply

local instance complementLPC (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceActualOriginalPhiSupply.LAST.txt" "PHIS:01:ORIGINAL_INPUTS_NOT_PASS")
  Lean.logInfo "PHIS:01:ORIGINAL_INPUTS_NOT_PASS"

private abbrev rho (K : Representative) (A : ChernSimonsFunctional.SmoothForm K)
    (hflat : ∀ p, complementCurvature K A.form p = 0) (b : Complement K) :=
  complementFlatHolonomy K A.form A.mem_su2 A.smooth hflat b

private abbrev product {G : Type} [Group G] (r : G →* SU2) (mu : G) :=
  groupCohomology.H0 (adjointRep r) × meridionalH1Image r mu

private def originalCompact (K : Representative) (A : ChernSimonsFunctional.SmoothForm K)
    (hflat : ∀ p, complementCurvature K A.form p = 0) (b : Complement K)
    (mu : FundamentalGroup (Complement K) b) : Prop :=
  ∀ c : meridionalH1Image (rho K A hflat b) mu,
    ∃ B : complementOriginalClosedOneForms K A.form A.mem_su2,
      HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B.val x)) ∧
      (complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ B =
        ((originalNativeMeridionalDeRhamEquiv K A.form A.mem_su2 A.smooth hflat b
          (actualComplementReferencePaths K b) mu).symm c).val

private def compactInput (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : ChernSimonsFunctional.SmoothForm K)
    (hflat : ∀ p, complementCurvature K A.form p = 0) (b : Complement K)
    (mu : FundamentalGroup (Complement K) b) : Prop :=
  ∀ c : meridionalH1Image (rho K A hflat b) mu,
    ∃ B : complementOriginalClosedOneForms K A.form A.mem_su2,
    ∃ Bn : ConeSmoothOneForm K HilbertSU2,
      nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A.form A.mem_su2) Bn = 0 ∧
      NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (fun p => Bn p)) ∧
      (∀ p v, toActual (Bn p v) = B.val p v) ∧
      (complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ B =
        ((originalNativeMeridionalDeRhamEquiv K A.form A.mem_su2 A.smooth hflat b
          (actualComplementReferencePaths K b) mu).symm c).val

private def harmonicInput (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : ChernSimonsFunctional.SmoothForm K) : Prop :=
  ∀ (Bn : ConeSmoothOneForm K HilbertSU2)
    (hclosed : nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A.form A.mem_su2) Bn = 0)
    (hBn : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (fun p => Bn p))),
    let alpha := toH K nu z0 (kphi_scalar_native_oneform K (fun p => Bn p)) hBn
    ∃ xi h : H K nu, scalarProjectionH K nu h = 0 ∧
      kphi_actual_scalar_weak_gradient K hnu z0 A.form A.mem_su2 A.smooth xi (alpha-h) ∧
      (h,0) ∈ (minimalHessian K hnu z0 A.form A.mem_su2 A.smooth).graph

private theorem compactInput_of_originalCompact (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle) (A : ChernSimonsFunctional.SmoothForm K)
    (hflat : ∀ p, complementCurvature K A.form p = 0) (b : Complement K)
    (mu : FundamentalGroup (Complement K) b) (hc : originalCompact K A hflat b mu) :
    compactInput K hnu z0 A hflat b mu := by
  intro c
  obtain ⟨B,hB,hclass⟩ := hc c
  let N : SmoothExtended K := originalPhysicalExtended K B.val
  let Bn : ConeSmoothOneForm K HilbertSU2 := N.2
  have hp (x : Complement K) (v : TangentSpace (𝓡 3) x) :
      N.1 x = 0 ∧ toActual (Bn x v) = B.val x v :=
    originalPhysicalExtended_apply K B.val x v
  have hs := originalPhysicalExtended_hasCompactSupport K nu z0 B.val hB
  have hN := smoothNativeField_memL2 K hnu z0 N hs
  have hf : smoothNativeField K N = kphi_scalar_native_oneform K (fun x => Bn x) := by
    funext x
    apply Prod.ext
    · exact (hp x 0).1
    · rfl
  refine ⟨B,Bn,BirthOriginalPhysicalClosedness.originalPhysicalExtended_closed
    K A.form A.mem_su2 B,?_,?_,hclass⟩
  · rw [← hf]
    exact hN
  · exact fun p v => (hp p v).2

private theorem originalCompact_of_bot (K : Representative)
    (A : ChernSimonsFunctional.SmoothForm K) (hflat : ∀ p, complementCurvature K A.form p = 0)
    (b : Complement K) (mu : FundamentalGroup (Complement K) b)
    (hbot : meridionalH1Image (rho K A hflat b) mu = ⊥) :
    originalCompact K A hflat b mu := by
  intro c
  have hc : c = 0 := by
    apply Subtype.ext
    have hm : c.val ∈ (⊥ : Submodule ℝ _) :=
      Eq.mp (congrArg (fun V : Submodule ℝ _ => c.val ∈ V) hbot) c.property
    change c.val = 0
    exact (Submodule.mem_bot ℝ).mp hm
  subst c
  refine ⟨0,?_,?_⟩
  · change HasCompactSupport (0 : Complement K → (ComplementCoordinates →L[ℝ] su2))
    exact HasCompactSupport.zero
  · let e := originalNativeMeridionalDeRhamEquiv K A.form A.mem_su2 A.smooth hflat b
      (actualComplementReferencePaths K b) mu
    change (complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ 0 =
      (e.symm 0).val
    exact (LinearMap.map_zero _).trans (congrArg Subtype.val e.symm.map_zero).symm

private theorem harmonicInput_of_actual_SA_compact (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle) (A : ChernSimonsFunctional.SmoothForm K)
    (hflat : ∀ p, complementCurvature K A.form p = 0)
    (hSA : (minimalHessian K hnu z0 A.form A.mem_su2 A.smooth).adjoint =
      minimalHessian K hnu z0 A.form A.mem_su2 A.smooth)
    (hcompact : IsCompactOperator (FixedConeBridge.nativeGraphValue K hnu z0
      A.form A.mem_su2 A.smooth)) : harmonicInput K hnu z0 A := by
  have hscalar := fun xi eta hw =>
    SourcePrivateGenericAPI.scalarWeakGradient_mem_minimalGraph K hnu z0
      A.form A.mem_su2 A.smooth hSA xi eta hw
  have hrange := SourcePrivateGenericAPI.scalarWeakGradient_range_isClosed K hnu z0
    A.form A.mem_su2 A.smooth hcompact hscalar
  intro Bn hclosed hBn
  exact SourcePrivateGenericAPI.closedOneForm_harmonic_projection K hnu z0
    A.form A.mem_su2 A.smooth hflat hSA hrange Bn hclosed hBn

private def productCast {G : Type} [Group G] {r s : G →* SU2} (h : r=s) (mu : G) :
    product r mu ≃ₗ[ℝ] product s mu := by
  subst s
  exact LinearEquiv.refl ℝ _

private def meridionalCast {G : Type} [Group G] {r s : G →* SU2} (h : r=s) (mu : G) :
    meridionalH1Image r mu ≃ₗ[ℝ] meridionalH1Image s mu := by
  subst s
  exact LinearEquiv.refl ℝ _

private theorem meridionalCast_val {G : Type} [Group G] {r s : G →* SU2} (h : r=s)
    (mu : G) (c : meridionalH1Image r mu) :
    (meridionalCast h mu c).val = Eq.mp
      (congrArg (fun r => (groupCohomology.H1 (adjointRep r) : Type)) h) c.val := by
  subst s
  rfl

private theorem castH1_injective {G : Type} [Group G] {r s : G →* SU2} (h : r=s) :
    Function.Injective (Eq.mp (congrArg (fun r => (groupCohomology.H1 (adjointRep r) : Type)) h)) := by
  subst s
  exact fun _ _ h => h

private theorem kernel_graph_zero {E : Type} [AddCommGroup E] [Module ℝ E]
    (T S : E →ₗ.[ℝ] E) (U : E ≃ₗ[ℝ] E)
    (h : ∀ x y, (x,y) ∈ T.graph ↔ (U x,U y) ∈ S.graph) (x : T.toFun.ker) :
    (U (x.val : E),0) ∈ S.graph := by
  have hz : T x.val = 0 :=
    (LinearPMap.toFun_eq_coe T x.val).symm.trans x.property
  have hx := T.mem_graph x.val
  rw [hz] at hx
  simpa only [map_zero] using (h (x.val : E) 0).mp hx

private def kernelImage {E : Type} [AddCommGroup E] [Module ℝ E]
    (T S : E →ₗ.[ℝ] E) (U : E ≃ₗ[ℝ] E)
    (h : ∀ x y, (x,y) ∈ T.graph ↔ (U x,U y) ∈ S.graph) (x : T.toFun.ker) : S.toFun.ker := by
  classical
  let hx := S.mem_graph_iff.mp (kernel_graph_zero T S U h x)
  exact ⟨Classical.choose hx,(Classical.choose_spec hx).2⟩

private theorem kernelImage_val {E : Type} [AddCommGroup E] [Module ℝ E]
    (T S : E →ₗ.[ℝ] E) (U : E ≃ₗ[ℝ] E)
    (h : ∀ x y, (x,y) ∈ T.graph ↔ (U x,U y) ∈ S.graph) (x : T.toFun.ker) :
    ((kernelImage T S U h x).val : E) = U (x.val : E) := by
  classical
  exact (Classical.choose_spec (S.mem_graph_iff.mp (kernel_graph_zero T S U h x))).1

private def kernelEquiv {E : Type} [AddCommGroup E] [Module ℝ E]
    (T S : E →ₗ.[ℝ] E) (U : E ≃ₗ[ℝ] E)
    (h : ∀ x y, (x,y) ∈ T.graph ↔ (U x,U y) ∈ S.graph) : T.toFun.ker ≃ₗ[ℝ] S.toFun.ker := by
  classical
  have hi : ∀ x y, (x,y) ∈ S.graph ↔ (U.symm x,U.symm y) ∈ T.graph := by
    intro x y
    simpa only [LinearEquiv.apply_symm_apply] using (h (U.symm x) (U.symm y)).symm
  exact
    { toFun := kernelImage T S U h
      invFun := kernelImage S T U.symm hi
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        simp only [kernelImage_val,LinearEquiv.symm_apply_apply]
      right_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        simp only [kernelImage_val,LinearEquiv.apply_symm_apply]
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        simp only [kernelImage_val,Submodule.coe_add,map_add]
      map_smul' := by
        intro c x
        apply Subtype.ext
        apply Subtype.ext
        simp only [kernelImage_val,Submodule.coe_smul,map_smul,RingHom.id_apply] }

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualOriginalPhiSupply.LAST.txt" "PHIS:02:KERNEL_RESTRICTION_NOT_PASS")
  Lean.logInfo "PHIS:02:KERNEL_RESTRICTION_NOT_PASS"

private theorem inverse_class_value (K : Representative) (A : ChernSimonsFunctional.SmoothForm K)
    (hflat : ∀ x, complementCurvature K A.form x = 0) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (mu : FundamentalGroup (Complement K) b)
    (c : meridionalH1Image (rho K A hflat b) mu) :
    complementOriginalDeRhamToGroupH1 K A.form A.mem_su2 A.smooth hflat b p
      ((originalNativeMeridionalDeRhamEquiv K A.form A.mem_su2 A.smooth hflat b p mu).symm c).val =
    c.val := by
  change (complementOriginalNativeDeRhamEquivGroupH1 K A.form A.mem_su2 A.smooth hflat b p)
    ((originalNativeMeridionalDeRhamEquiv K A.form A.mem_su2 A.smooth hflat b p mu).symm c).val = c.val
  exact congrArg Subtype.val
    ((originalNativeMeridionalDeRhamEquiv K A.form A.mem_su2 A.smooth hflat b p mu).apply_symm_apply c)

private theorem class_eq_of_value (K : Representative) (A : ChernSimonsFunctional.SmoothForm K)
    (hflat : ∀ x, complementCurvature K A.form x = 0) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (mu : FundamentalGroup (Complement K) b)
    (B : complementOriginalClosedOneForms K A.form A.mem_su2)
    (c : meridionalH1Image (rho K A hflat b) mu)
    (hv : complementOriginalDeRhamToGroupH1 K A.form A.mem_su2 A.smooth hflat b p
      ((complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ B) = c.val) :
    (complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ B =
      ((originalNativeMeridionalDeRhamEquiv K A.form A.mem_su2 A.smooth hflat b p mu).symm c).val := by
  apply (complementOriginalNativeDeRhamEquivGroupH1 K A.form A.mem_su2 A.smooth hflat b p).injective
  change complementOriginalDeRhamToGroupH1 K A.form A.mem_su2 A.smooth hflat b p _ =
    complementOriginalDeRhamToGroupH1 K A.form A.mem_su2 A.smooth hflat b p _
  rw [hv,inverse_class_value]

private theorem originalCompact_congr (K : Representative) (A B : ChernSimonsFunctional.SmoothForm K)
    (h : A=B) (hA : ∀ x, complementCurvature K A.form x = 0)
    (hB : ∀ x, complementCurvature K B.form x = 0) (b : Complement K)
    (mu : FundamentalGroup (Complement K) b) :
    originalCompact K A hA b mu ↔ originalCompact K B hB b mu := by
  subst B
  rfl

private def targetBaselineSmooth (m : ℕ) (hm : 2 ≤ m) :
    ChernSimonsFunctional.SmoothForm (TargetConvention.targetRepresentative m) :=
  ⟨(targetBaseline m hm).form,(targetBaseline m hm).mem_su2,(targetBaseline m hm).smooth⟩

private theorem targetBaselineSmooth_flat (m : ℕ) (hm : 2 ≤ m) :
    ∀ p, complementCurvature (TargetConvention.targetRepresentative m)
      (targetBaselineSmooth m hm).form p = 0 := (targetBaseline m hm).flat

private theorem pulledBaseline_originalCompact (m : ℕ) (hm : 2 ≤ m) (n : ℕ)
    (hnu : 0 < (n : ℝ)) (z0 : Circle) :
    let K := SourceMarkedFamilyAlignment.sourceRepresentative m
    let D := targetBaselineSmooth m hm
    let F := SourceCanonicalHolonomyReadback.fixedMap m hm
    let A := SourceNativePullbackNaturality.framedPullback F SourceExistingFamilyTransport.sourceWeyl D
    let hA := SourceNativePullbackNaturality.framedPullback_flat F SourceExistingFamilyTransport.sourceWeyl
      D (targetBaselineSmooth_flat m hm)
    originalCompact K A hA (SourceCanonicalHolonomyReadback.sourceBasepoint m)
      (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian K) := by
  dsimp only
  let K := SourceMarkedFamilyAlignment.sourceRepresentative m
  let D := targetBaselineSmooth m hm
  let hD := targetBaselineSmooth_flat m hm
  let F := SourceCanonicalHolonomyReadback.fixedMap m hm
  let A := SourceNativePullbackNaturality.framedPullback F SourceExistingFamilyTransport.sourceWeyl D
  let hA := SourceNativePullbackNaturality.framedPullback_flat F SourceExistingFamilyTransport.sourceWeyl D hD
  let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
  let p := actualComplementReferencePaths K b
  let mu := _root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian K
  let e := SourceAdjointH1Transport.nativeMeridionalH1Equiv m hm D hD
  intro cS
  let cT := e.symm cS
  obtain ⟨BT,hcompactT,hpointT,hclosedT,hsupportT,hL2T,hclassT⟩ :=
    (Task0608OriginalCompactL2Representatives.kphi_original_compact_L2_representatives
      m hm n hnu z0).1 cT
  obtain ⟨BS,hPB⟩ := SourceOriginalClosedPullback.actual_original_pullback_closed_exists m hm D BT
  have hc := SourceOriginalPrimitiveClassTransport.actual_compact_originalDeRham_class_naturality
    m hm D hD (targetReferencePaths m) p BT BS hPB hcompactT
  have hvalueT : complementOriginalDeRhamToGroupH1 (TargetConvention.targetRepresentative m)
      D.form D.mem_su2 D.smooth hD (targetBasepoint m) (targetReferencePaths m)
      ((complementOriginalExactOneForms (TargetConvention.targetRepresentative m)
        D.form D.mem_su2 D.smooth).mkQ BT) = cT.val := by
    have _hD_record : D =
        (⟨(targetBaseline m hm).form,(targetBaseline m hm).mem_su2,
          (targetBaseline m hm).smooth⟩ :
          ChernSimonsFunctional.SmoothForm (TargetConvention.targetRepresentative m)) := rfl
    have hclassD :
        (complementOriginalExactOneForms (TargetConvention.targetRepresentative m)
          D.form D.mem_su2 D.smooth).mkQ BT =
          ((originalNativeMeridionalDeRhamEquiv (TargetConvention.targetRepresentative m)
            D.form D.mem_su2 D.smooth hD (targetBasepoint m) (targetReferencePaths m)
            (targetBasedMeridian m)).symm cT).val := by
      simpa only [D,targetBaselineSmooth] using hclassT
    exact (congrArg
      (complementOriginalDeRhamToGroupH1 (TargetConvention.targetRepresentative m)
        D.form D.mem_su2 D.smooth hD (targetBasepoint m) (targetReferencePaths m)) hclassD).trans
      (inverse_class_value _ D hD (targetBasepoint m) (targetReferencePaths m)
        (targetBasedMeridian m) cT)
  have hvalueS : complementOriginalDeRhamToGroupH1 K A.form A.mem_su2 A.smooth hA b p
      ((complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ BS) = cS.val := by
    calc
      _ = SourceAdjointH1Transport.nativeH1Equiv m hm D hD
          (complementOriginalDeRhamToGroupH1 (TargetConvention.targetRepresentative m)
            D.form D.mem_su2 D.smooth hD (targetBasepoint m) (targetReferencePaths m)
            ((complementOriginalExactOneForms (TargetConvention.targetRepresentative m)
              D.form D.mem_su2 D.smooth).mkQ BT)) := hc.2
      _ = SourceAdjointH1Transport.nativeH1Equiv m hm D hD cT.val := by rw [hvalueT]
      _ = (e cT).val := rfl
      _ = cS.val := congrArg Subtype.val (e.apply_symm_apply cS)
  exact ⟨BS,hc.1,class_eq_of_value K A hA b p mu BS cS hvalueS⟩

private theorem baselineSource_originalCompact (m : ℕ) (hm : 2 ≤ m) (n : ℕ)
    (hnu : 0 < (n : ℝ)) (z0 : Circle) :
    originalCompact (SourceActualBaselineCompactGaugeR2.sourceK m)
      (SourceActualBaselineCompactGaugeR2.baselineSource m hm)
      (SourceActualBaselineCompactGaugeR2.baselineSource_flat m hm)
      (SourceCanonicalHolonomyReadback.sourceBasepoint m)
      (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian (SourceActualBaselineCompactGaugeR2.sourceK m)) := by
  let K := SourceActualBaselineCompactGaugeR2.sourceK m
  let A0 := SourceActualBaselineCompactGaugeR2.baselineSource m hm
  let D := targetBaselineSmooth m hm
  let F := SourceCanonicalHolonomyReadback.fixedMap m hm
  let AS := SourceNativePullbackNaturality.framedPullback F SourceExistingFamilyTransport.sourceWeyl D
  let hAS := SourceNativePullbackNaturality.framedPullback_flat F SourceExistingFamilyTransport.sourceWeyl
    D (targetBaselineSmooth_flat m hm)
  have he : A0 = AS :=
    SourceActualOriginalPhiBaselineBinding.sourceReferenceAF_birth_eq_pulledBaseline m hm
  exact (originalCompact_congr K A0 AS he
    (SourceActualBaselineCompactGaugeR2.baselineSource_flat m hm) hAS
    (SourceCanonicalHolonomyReadback.sourceBasepoint m)
    (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian K)).mpr
      (pulledBaseline_originalCompact m hm n hnu z0)

private theorem baselineB_originalCompact (m : ℕ) (hm : 2 ≤ m) (n : ℕ)
    (hnu : 0 < (n : ℝ)) (z0 : Circle) :
    originalCompact (SourceActualBaselineCompactGaugeR2.sourceK m)
      (SourceActualBaselineCompactGaugeR2.baselineNormalized m hm)
      (SourceActualBaselineCompactGaugeR2.baselineNormalized_flat m hm)
      (SourceCanonicalHolonomyReadback.sourceBasepoint m)
      (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian (SourceActualBaselineCompactGaugeR2.sourceK m)) := by
  have transport :
      ∀ (I : Type) (F : I → Type) (P : ∀ i, F i → Prop)
        (r s : I) (hr : r = s) (X Y : Type) (PX : X → Prop) (PY : Y → Prop)
        (fX : X → F s) (fY : Y → F r) (T : X → Y),
        (∀ x, PX x → PY (T x) ∧
          Eq.mp (congrArg F hr) (fY (T x)) = fX x) →
        (∀ c : {v : F s // P s v}, ∃ x, PX x ∧ fX x = c.val) →
        ∀ c : {v : F r // P r v}, ∃ y, PY y ∧ fY y = c.val := by
    as_aux_lemma =>
      intro I F P r s hr
      cases hr
      intro X Y PX PY fX fY T hT hC c
      obtain ⟨x,hx,hvalue⟩ := hC c
      obtain ⟨hy,heq⟩ := hT x hx
      exact ⟨T x,hy,heq.trans hvalue⟩
  let K := SourceActualBaselineCompactGaugeR2.sourceK m
  let A := SourceActualBaselineCompactGaugeR2.baselineSource m hm
  let B := SourceActualBaselineCompactGaugeR2.baselineNormalized m hm
  let hA := SourceActualBaselineCompactGaugeR2.baselineSource_flat m hm
  let hB := SourceActualBaselineCompactGaugeR2.baselineNormalized_flat m hm
  let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
  let p := actualComplementReferencePaths K b
  let mu := _root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian K
  have hr : rho K B hB b = rho K A hA b :=
    SourceActualBaselineCompactGaugeR2.baselineRho_eq m hm
  have hCA : ∀ c : meridionalH1Image (rho K A hA b) mu,
      ∃ BS : complementOriginalClosedOneForms K A.form A.mem_su2,
        HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from BS.val x)) ∧
        complementOriginalDeRhamToGroupH1 K A.form A.mem_su2 A.smooth hA b p
          ((complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ BS) = c.val := by
    intro c
    obtain ⟨BS,hcompact,hclass⟩ := baselineSource_originalCompact m hm n hnu z0 c
    refine ⟨BS,hcompact,?_⟩
    exact (congrArg
      (fun q : ComplementOriginalNativeDeRhamH1 K A.form A.mem_su2 A.smooth =>
        (show (groupCohomology.H1 (adjointRep (rho K A hA b)) : Type) from
          complementOriginalDeRhamToGroupH1 K A.form A.mem_su2 A.smooth hA b p q))
      hclass).trans (inverse_class_value K A hA b p mu c)
  intro cB
  obtain ⟨BB,hcompactB,hvalueB⟩ := transport
    (FundamentalGroup (Complement K) b →* SU2)
    (fun r => (groupCohomology.H1 (adjointRep r) : Type))
    (fun r v => v ∈ meridionalH1Image r mu)
    (rho K B hB b) (rho K A hA b) hr
    (complementOriginalClosedOneForms K A.form A.mem_su2)
    (complementOriginalClosedOneForms K B.form B.mem_su2)
    (fun BS => HasCompactSupport
      (fun x => (show ComplementCoordinates →L[ℝ] su2 from BS.val x)))
    (fun BB => HasCompactSupport
      (fun x => (show ComplementCoordinates →L[ℝ] su2 from BB.val x)))
    (fun BS => complementOriginalDeRhamToGroupH1 K A.form A.mem_su2 A.smooth hA b p
      ((complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ BS))
    (fun BB => complementOriginalDeRhamToGroupH1 K B.form B.mem_su2 B.smooth hB b p
      ((complementOriginalExactOneForms K B.form B.mem_su2 B.smooth).mkQ BB))
    (SourceActualBaselineCompactGaugeR2.baselineGaugeClosed m hm)
    (fun BS hBS =>
      (SourceActualBaselineCompactGaugeR2.actual_baseline_compact_gauge m hm BS hBS).2)
    hCA cB
  exact ⟨BB,hcompactB,class_eq_of_value K B hB b p mu BB cB hvalueB⟩


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualOriginalPhiSupply.LAST.txt" "PHIS:03:ACTUAL_BASELINE_COMPACT_NOT_PASS")
  Lean.logInfo "PHIS:03:ACTUAL_BASELINE_COMPACT_NOT_PASS"


/- The strict endpoints have zero meridional image. This is transported through
   the actual native H1 equivalence, not inferred from a determinant or an
   unbased character. -/
private theorem submodule_bot_of_equiv {V W : Type}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (S : Submodule ℝ V) (T : Submodule ℝ W) (e : S ≃ₗ[ℝ] T)
    (hS : S = ⊥) : T = ⊥ := by
  apply le_antisymm
  · intro x hx
    have hz : e.symm ⟨x,hx⟩ = 0 := by
      apply Subtype.ext
      have hm : (e.symm ⟨x,hx⟩).val ∈ (⊥ : Submodule ℝ V) := by
        rw [← hS]
        exact (e.symm ⟨x,hx⟩).property
      change (e.symm ⟨x,hx⟩).val = 0
      exact (Submodule.mem_bot ℝ).mp hm
    have he : (⟨x,hx⟩ : T) = 0 := by
      simpa only [LinearEquiv.apply_symm_apply,map_zero] using congrArg e hz
    apply (Submodule.mem_bot ℝ).mpr
    simpa only [Submodule.coe_zero] using congrArg Subtype.val he
  · exact bot_le

private theorem residueSource_meridional_bot (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (hlo : birthTargetLowerResidue m < lambda.val) :
    meridionalH1Image
      (SourceCanonicalHolonomyReadback.nativeSourceRepresentation m hm
        (HonestLift.retainedFull m hm lambda)
        (SourceCanonicalHolonomyReadback.retainedFull_flat m hm lambda))
      (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian
        (SourceMarkedFamilyAlignment.sourceRepresentative m)) = ⊥ := by
  have ht : meridionalH1Image
      (SourceCanonicalHolonomyReadback.nativeTargetRepresentation m hm
        (HonestLift.retainedFull m hm lambda)
        (SourceCanonicalHolonomyReadback.retainedFull_flat m hm lambda))
      (targetBasedMeridian m) = ⊥ := by
    rw [SourceCanonicalHolonomyReadback.retainedFull_holonomy]
    exact (target_full_residue_native_cohomology m hm lambda hlo).2.2.1
  exact submodule_bot_of_equiv _ _
    (SourceAdjointH1Transport.nativeMeridionalH1Equiv m hm
      (HonestLift.retainedFull m hm lambda)
      (SourceCanonicalHolonomyReadback.retainedFull_flat m hm lambda)) ht

private theorem referenceSource_meridional_bot (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (hlo : birthTargetLowerResidue m < lambda.val) :
    meridionalH1Image
      (SourceCanonicalHolonomyReadback.nativeSourceRepresentation m hm
        (HonestLift.retainedReference m hm lambda)
        (SourceCanonicalHolonomyReadback.retainedReference_flat m hm lambda))
      (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian
        (SourceMarkedFamilyAlignment.sourceRepresentative m)) = ⊥ := by
  have ht : meridionalH1Image
      (SourceCanonicalHolonomyReadback.nativeTargetRepresentation m hm
        (HonestLift.retainedReference m hm lambda)
        (SourceCanonicalHolonomyReadback.retainedReference_flat m hm lambda))
      (targetBasedMeridian m) = ⊥ := by
    simpa only [SourceCanonicalHolonomyReadback.nativeTargetRepresentation,
      HonestLift.retainedReference] using
      target_reference_chamber_meridionalH1Image_eq_bot m hm lambda.val hlo lambda.property.2
  exact submodule_bot_of_equiv _ _
    (SourceAdjointH1Transport.nativeMeridionalH1Equiv m hm
      (HonestLift.retainedReference m hm lambda)
      (SourceCanonicalHolonomyReadback.retainedReference_flat m hm lambda)) ht

private theorem referenceB_originalCompact_strict (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (hlo : birthTargetLowerResidue m < lambda.val) :
    originalCompact (SourceMarkedFamilyAlignment.sourceRepresentative m)
      (SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val)
      (SourceNormalizedBHolonomyReadback.referenceB_flat m hm lambda)
      (SourceCanonicalHolonomyReadback.sourceBasepoint m)
      (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian
        (SourceMarkedFamilyAlignment.sourceRepresentative m)) := by
  apply originalCompact_of_bot
  change meridionalH1Image (complementFlatHolonomy _ _ _ _ _ _) _ = ⊥
  rw [SourceNormalizedBHolonomyReadback.referenceB_based_holonomy]
  exact referenceSource_meridional_bot m hm lambda hlo

private theorem residueB_originalCompact_strict (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (hlo : birthTargetLowerResidue m < lambda.val) :
    originalCompact (SourceMarkedFamilyAlignment.sourceRepresentative m)
      (SourceOriginalCollarGaugeNormalization.residueB m hm lambda)
      (SourceNormalizedBHolonomyReadback.residueB_flat m hm lambda)
      (SourceCanonicalHolonomyReadback.sourceBasepoint m)
      (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian
        (SourceMarkedFamilyAlignment.sourceRepresentative m)) := by
  apply originalCompact_of_bot
  change meridionalH1Image (complementFlatHolonomy _ _ _ _ _ _) _ = ⊥
  rw [SourceNormalizedBHolonomyReadback.residueB_based_holonomy]
  exact residueSource_meridional_bot m hm lambda hlo

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualOriginalPhiSupply.LAST.txt" "PHIS:04:STRICT_ENDPOINTS_NOT_PASS")
  Lean.logInfo "PHIS:04:STRICT_ENDPOINTS_NOT_PASS"

/- All constructor inputs are the original ones. The canonical collar supplies
   eta and mu; the two analytic inputs below are discharged for the actual B.
   No compactness or harmonic certificate is added to the public endpoint. -/
private theorem canonicalPhi_of_actual_inputs (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle) (A : ChernSimonsFunctional.SmoothForm K)
    (hflat : ∀ p, complementCurvature K A.form p = 0)
    (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (rA : ℝ) (hrA : 0 < rA) (hcollar : NativeCollarNormalForm K A.form omega beta rA)
    (hc : compactInput K hnu z0 A hflat (canonicalBasepoint K)
      (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian K))
    (hh : harmonicInput K hnu z0 A) :
    Nonempty ((minimalHessian K hnu z0 A.form A.mem_su2 A.smooth).toFun.ker ≃ₗ[ℝ]
      product (rho K A hflat (canonicalBasepoint K))
        (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian K)) := by
  have hreg : kphiNativeCanonicalRegularity K A.form := by
    simpa only [kphiNativeCanonicalRegularity,boundaryMatrixAddCommGroup,
      boundaryMatrixModule,boundaryMatrixTopology] using A.smooth
  have hctor := SourceOriginalPhiConstructorAPI.actualPhi_of_compact_harmonic K hnu z0
    A.form A.mem_su2 hreg hflat (canonicalBasepoint K) omega beta hbeta rA hrA hcollar
    (collarBaseRadius K) (collarBaseRadius_pos K) (collarBaseRadius_lt_tube K) 1
    (collarRadialWhisker K (canonicalBasepoint K) (canonicalCollarReferencePaths K))
  dsimp only at hctor
  rw [canonicalCollarMeridian_eq_complementMeridian] at hctor
  exact hctor hc hh

private theorem referenceB_phi (m : ℕ) (hm : 2 ≤ m) (n : ℕ)
    (hnu : 0 < (n : ℝ)) (z0 : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m)
    (hc : originalCompact (SourceMarkedFamilyAlignment.sourceRepresentative m)
      (SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val)
      (SourceNormalizedBHolonomyReadback.referenceB_flat m hm lambda)
      (SourceCanonicalHolonomyReadback.sourceBasepoint m)
      (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian
        (SourceMarkedFamilyAlignment.sourceRepresentative m))) :
    let K := SourceMarkedFamilyAlignment.sourceRepresentative m
    let B := SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val
    Nonempty ((minimalHessian K hnu z0 B.form B.mem_su2 B.smooth).toFun.ker ≃ₗ[ℝ]
      product (rho K B (SourceNormalizedBHolonomyReadback.referenceB_flat m hm lambda)
        (SourceCanonicalHolonomyReadback.sourceBasepoint m))
        (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian K)) := by
  dsimp only
  have hB := SourceNormalizedBNativeConsumers.reference_endpoint_native m hm hnu z0 hlarge lambda
  exact canonicalPhi_of_actual_inputs _ hnu z0 _
    (SourceNormalizedBHolonomyReadback.referenceB_flat m hm lambda) lambda.val
    (_root_.KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.sourceBeta m hm lambda.val (targetReferenceBeta m hm lambda.val))
    (SourceOriginalCollarGaugeNormalization.reference_longitude_smooth m hm lambda.val)
    (SourceOriginalCollarGaugeNormalization.r0 m hm)
    (SourceOriginalCollarGaugeNormalization.radius_spec m hm).1
    (SourceOriginalCollarGaugeNormalization.reference_collar m hm lambda.val)
    (compactInput_of_originalCompact _ hnu z0 _
      (SourceNormalizedBHolonomyReadback.referenceB_flat m hm lambda) _ _ hc)
    (harmonicInput_of_actual_SA_compact _ hnu z0 _
      (SourceNormalizedBHolonomyReadback.referenceB_flat m hm lambda) hB.2.1 hB.2.2)

private theorem residueB_phi (m : ℕ) (hm : 2 ≤ m) (n : ℕ)
    (hnu : 0 < (n : ℝ)) (z0 : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m)
    (hlo : birthTargetLowerResidue m < lambda.val) :
    let K := SourceMarkedFamilyAlignment.sourceRepresentative m
    let B := SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    Nonempty ((minimalHessian K hnu z0 B.form B.mem_su2 B.smooth).toFun.ker ≃ₗ[ℝ]
      product (rho K B (SourceNormalizedBHolonomyReadback.residueB_flat m hm lambda)
        (SourceCanonicalHolonomyReadback.sourceBasepoint m))
        (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian K)) := by
  dsimp only
  have hB := SourceNormalizedBNativeConsumers.residue_endpoint_native m hm hnu z0 hlarge lambda
  exact canonicalPhi_of_actual_inputs _ hnu z0 _
    (SourceNormalizedBHolonomyReadback.residueB_flat m hm lambda) lambda.val
    (_root_.KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization.sourceBeta m hm lambda.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda)))
    (SourceOriginalCollarGaugeNormalization.residue_longitude_smooth m hm lambda)
    (SourceOriginalCollarGaugeNormalization.r0 m hm)
    (SourceOriginalCollarGaugeNormalization.radius_spec m hm).1
    (SourceOriginalCollarGaugeNormalization.residue_collar m hm lambda)
    (compactInput_of_originalCompact _ hnu z0 _
      (SourceNormalizedBHolonomyReadback.residueB_flat m hm lambda) _ _
      (residueB_originalCompact_strict m hm lambda hlo))
    (harmonicInput_of_actual_SA_compact _ hnu z0 _
      (SourceNormalizedBHolonomyReadback.residueB_flat m hm lambda) hB.2.1 hB.2.2)

/- A graph equality is restricted to the genuine kernels in the same H. Only
   the product representation is then transported by the proved based rho law. -/
private theorem phi_of_same_H_graph (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle) (A B : ChernSimonsFunctional.SmoothForm K)
    (hB : ∀ p, complementCurvature K B.form p = 0) (b : Complement K)
    (mu : FundamentalGroup (Complement K) b)
    (r : FundamentalGroup (Complement K) b →* SU2)
    (U : H K nu ≃ₗ[ℝ] H K nu)
    (hgraph : ∀ x y,
      (x,y) ∈ (minimalHessian K hnu z0 A.form A.mem_su2 A.smooth).graph ↔
      (U x,U y) ∈ (minimalHessian K hnu z0 B.form B.mem_su2 B.smooth).graph)
    (hr : rho K B hB b = r)
    (hphi : Nonempty ((minimalHessian K hnu z0 B.form B.mem_su2 B.smooth).toFun.ker ≃ₗ[ℝ]
      product (rho K B hB b) mu)) :
    Nonempty ((minimalHessian K hnu z0 A.form A.mem_su2 A.smooth).toFun.ker ≃ₗ[ℝ]
      product r mu) := by
  obtain ⟨eB⟩ := hphi
  exact ⟨(kernelEquiv _ _ U hgraph).trans (eB.trans (productCast hr mu))⟩

private theorem baselinePhi (m : ℕ) (hm : 2 ≤ m) (n : ℕ)
    (hnu : 0 < (n : ℝ)) (z0 : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ)) :
    let K := SourceMarkedFamilyAlignment.sourceRepresentative m
    let A := SourceActualBaselineCompactGaugeR2.baselineSource m hm
    let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
    let mu := _root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian K
    Nonempty ((minimalHessian K hnu z0 A.form A.mem_su2 A.smooth).toFun.ker ≃ₗ[ℝ]
      product (rho K A (SourceActualBaselineCompactGaugeR2.baselineSource_flat m hm) b) mu) := by
  dsimp only
  let lambda := HonestLift.birthResidue m hm
  let G := SourceNativeCollarGaugeTransport.referenceGauge m hm lambda.val
  let U := SourceNativeCollarGaugeTransport.l2Gauge (n : ℝ) G
  have hg := (SourceNativeCollarGaugeTransport.referenceGraph_transport m hm lambda.val hnu z0).1
  exact phi_of_same_H_graph _ hnu z0 _ _
    (SourceActualBaselineCompactGaugeR2.baselineNormalized_flat m hm) _ _ _ U.toLinearEquiv
    (fun x y => hg (x,y)) (SourceActualBaselineCompactGaugeR2.baselineRho_eq m hm)
    (referenceB_phi m hm n hnu z0 hlarge lambda (baselineB_originalCompact m hm n hnu z0))

private theorem residuePhi (m : ℕ) (hm : 2 ≤ m) (n : ℕ)
    (hnu : 0 < (n : ℝ)) (z0 : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m) (hlo : birthTargetLowerResidue m < lambda.val) :
    let K := SourceMarkedFamilyAlignment.sourceRepresentative m
    let A := SourceNFScalarReadbackV2.sourceResidueAF m hm lambda
    let r := SourceCanonicalHolonomyReadback.nativeSourceRepresentation m hm
      (HonestLift.retainedFull m hm lambda)
      (SourceCanonicalHolonomyReadback.retainedFull_flat m hm lambda)
    Nonempty ((minimalHessian K hnu z0 A.form A.mem_su2 A.smooth).toFun.ker ≃ₗ[ℝ]
      product r (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian K)) := by
  dsimp only
  let U := SourceNativeCollarGaugeTransport.l2Gauge (n : ℝ)
    (SourceNativeCollarGaugeTransport.residueGauge m hm lambda)
  have hg := (SourceNativeCollarGaugeTransport.residueGraph_transport m hm lambda hnu z0).1
  exact phi_of_same_H_graph _ hnu z0 _ _
    (SourceNormalizedBHolonomyReadback.residueB_flat m hm lambda) _ _ _ U.toLinearEquiv
    (fun x y => hg (x,y)) (SourceNormalizedBHolonomyReadback.residueB_based_holonomy m hm lambda)
    (residueB_phi m hm n hnu z0 hlarge lambda hlo)

private theorem referencePhi (m : ℕ) (hm : 2 ≤ m) (n : ℕ)
    (hnu : 0 < (n : ℝ)) (z0 : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m) (hlo : birthTargetLowerResidue m < lambda.val) :
    let K := SourceMarkedFamilyAlignment.sourceRepresentative m
    let A := SourceNFScalarReadbackV2.sourceReferenceAF m hm lambda.val
    let r := SourceCanonicalHolonomyReadback.nativeSourceRepresentation m hm
      (HonestLift.retainedReference m hm lambda)
      (SourceCanonicalHolonomyReadback.retainedReference_flat m hm lambda)
    Nonempty ((minimalHessian K hnu z0 A.form A.mem_su2 A.smooth).toFun.ker ≃ₗ[ℝ]
      product r (_root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian K)) := by
  dsimp only
  let U := SourceNativeCollarGaugeTransport.l2Gauge (n : ℝ)
    (SourceNativeCollarGaugeTransport.referenceGauge m hm lambda.val)
  have hg := (SourceNativeCollarGaugeTransport.referenceGraph_transport m hm lambda.val hnu z0).1
  exact phi_of_same_H_graph _ hnu z0 _ _
    (SourceNormalizedBHolonomyReadback.referenceB_flat m hm lambda) _ _ _ U.toLinearEquiv
    (fun x y => hg (x,y)) (SourceNormalizedBHolonomyReadback.referenceB_based_holonomy m hm lambda)
    (referenceB_phi m hm n hnu z0 hlarge lambda
      (referenceB_originalCompact_strict m hm lambda hlo))

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualOriginalPhiSupply.LAST.txt" "PHIS:05:ACTUAL_CONSTRUCTOR_AND_GRAPH_NOT_PASS")
  Lean.logInfo "PHIS:05:ACTUAL_CONSTRUCTOR_AND_GRAPH_NOT_PASS"

/- The sole public contract is the original target with the explicit P7 R2
   namespace binding. All compact/harmonic/collar/graph inputs are supplied
   above. This source has not been elaborated in a coherent first namespace. -/
theorem actual_source_original_phi :
∀ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
  (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
  (z0 : Circle),
  let K := SourceMarkedFamilyAlignment.sourceRepresentative m
  let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
  let mu := _root_.KnotHolonomy.Family.KnotExteriorPeripheralLoops.complementMeridian K
  let A0 := SourceActualBaselineCompactGaugeR2.baselineSource m hm
  let rho0 := complementFlatHolonomy K A0.form A0.mem_su2 A0.smooth
    (SourceActualBaselineCompactGaugeR2.baselineSource_flat m hm) b
  Nonempty ((minimalHessian K hnu z0 A0.form A0.mem_su2 A0.smooth).toFun.ker ≃ₗ[ℝ]
    (groupCohomology.H0 (adjointRep rho0) × meridionalH1Image rho0 mu)) ∧
  ∀ (lambda : birthTargetResidueInterval m), birthTargetLowerResidue m < lambda.val →
    let AF := SourceNFScalarReadbackV2.sourceResidueAF m hm lambda
    let AR := SourceNFScalarReadbackV2.sourceReferenceAF m hm lambda.val
    let rhoF := SourceCanonicalHolonomyReadback.nativeSourceRepresentation m hm
      (HonestLift.retainedFull m hm lambda)
      (SourceCanonicalHolonomyReadback.retainedFull_flat m hm lambda)
    let rhoR := SourceCanonicalHolonomyReadback.nativeSourceRepresentation m hm
      (HonestLift.retainedReference m hm lambda)
      (SourceCanonicalHolonomyReadback.retainedReference_flat m hm lambda)
    Nonempty ((minimalHessian K hnu z0 AF.form AF.mem_su2 AF.smooth).toFun.ker ≃ₗ[ℝ]
      (groupCohomology.H0 (adjointRep rhoF) × meridionalH1Image rhoF mu)) ∧
    Nonempty ((minimalHessian K hnu z0 AR.form AR.mem_su2 AR.smooth).toFun.ker ≃ₗ[ℝ]
      (groupCohomology.H0 (adjointRep rhoR) × meridionalH1Image rhoR mu)) := by
  intro m hm n hnu hlarge z0
  dsimp only
  refine ⟨baselinePhi m hm n hnu z0 hlarge, ?_⟩
  intro lambda hlo
  exact ⟨residuePhi m hm n hnu z0 hlarge lambda hlo,
    referencePhi m hm n hnu z0 hlarge lambda hlo⟩

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualOriginalPhiSupply.LAST.txt" "PHIS:SOURCE_EOF_NOT_PASS")
  Lean.logInfo "PHIS:SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ProofExecution20261021.SourceActualOriginalPhiSupply

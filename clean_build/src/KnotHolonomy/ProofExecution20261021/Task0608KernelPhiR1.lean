import KnotHolonomy.ProofExecution20261021.Task0608KernelClassesR1
import KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionR6
import KnotHolonomy.ProofExecution20261021.Task0608KernelMeasure
import KnotHolonomy.ProofExecution20261021.Task0608KernelResidueAndPrimitive
import KnotHolonomy.ProofExecution20261021.Task0608OriginalCompactL2Representatives
import KnotHolonomy.ProofExecution20261021.Task0608OriginalHarmonicProjection
import KnotHolonomy.Handoff20261011.ActualTargetBirthRestriction
import KnotHolonomy.Handoff20261011.ActualTargetBirthFullCohomology
import KnotHolonomy.Handoff20261011.ActualTargetBirthAbelianChamber
import KnotHolonomy.FullContracts20261013.IndexContracts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
DRAFT — not registered, parsed, elaborated or executed.

Owned scope: the fixed A-PHI then A-KERNEL only. Constructor and KR are
unready draft dependencies. In particular the KR import is anticipatory.
Existing R1, KM0/5/6, compactrep and harmonic parents are never recompiled here.

The source now contains complete candidate bodies for the finite algebra,
actual family/meridian/class-zero/compact/harmonic assembly, the bounded actual
reference-path dictionary, all three original Phi branches and A-KERNEL.
These are UNELABORATED candidates, not Lean-validated mathematical results.
The explicit path formula is in temp/n6phi/PATH_DICTIONARY.json; the source
proves its based affine/coboundary comparison rather than asserting p=q.
No reference-path equality, extra original provider, scalar minimal-domain
hypothesis, raw-su2 isometry of toActual or successful proof is assumed.

Fixed public names:
 Task0608KernelPhi.originalPhi
 Task0608KernelPhi.actual_endpointKernelData
Both literal public types have the canonical eight physical letI dictionaries.
Registration/Native remain HOLD until actual parent artifacts and Root gate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry SphereIntegration
open FlatCorrespondence RepresentationDeformation
open SingularAnalysis SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261021.Task0608KernelClasses
open KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection
open KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.BirthMeridionalDeRham
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Handoff20261011.BirthMeridionalCohomology
open KnotHolonomy.Handoff20261011.BirthMeridionalRestriction
open KnotHolonomy.ProofContracts20261013.ConeSpatial
open KnotHolonomy.FullContracts20261013.AnalyticDomains
open KnotHolonomy.FullContracts20261013.IndexContracts
open scoped BigOperators ENNReal NNReal Manifold ContDiff InnerProductSpace
open scoped Matrix Matrix.Norms.Elementwise

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

namespace KnotHolonomy.ProofExecution20261021.Task0608KernelPhi

universe uV uZ0 uZ1 uR uE

section Algebra
variable {V : Type uV} {Z0 : Type uZ0} {Z1 : Type uZ1}
  [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Z0] [Module ℝ Z0]
  [AddCommGroup Z1] [Module ℝ Z1]

/-- The fixed linear map is specified before proving its bijectivity. -/
def assemblePhiLinear (p : V →ₗ[ℝ] Z0) (c : V →ₗ[ℝ] Z1) :
    V →ₗ[ℝ] (Z0 × Z1) := p.prod c

/-- Nonlinear witness choices occur only in the proof of Surjective. -/
def assemblePhiEquiv (p : V →ₗ[ℝ] Z0) (c : V →ₗ[ℝ] Z1)
    (hinj : Function.Injective (assemblePhiLinear p c))
    (hsurj : Function.Surjective (assemblePhiLinear p c)) :
    V ≃ₗ[ℝ] (Z0 × Z1) :=
  LinearEquiv.ofBijective (assemblePhiLinear p c) ⟨hinj, hsurj⟩

theorem assemblePhiLinear_whole_value_rfl :
    @assemblePhiLinear V Z0 Z1 _ _ _ _ _ _ =
      (fun (p : V →ₗ[ℝ] Z0) (c : V →ₗ[ℝ] Z1) => p.prod c) := rfl

theorem assemblePhiEquiv_whole_value_rfl :
    @assemblePhiEquiv V Z0 Z1 _ _ _ _ _ _ =
      (fun (p : V →ₗ[ℝ] Z0) (c : V →ₗ[ℝ] Z1)
        (hinj : Function.Injective (assemblePhiLinear p c))
        (hsurj : Function.Surjective (assemblePhiLinear p c)) =>
        LinearEquiv.ofBijective (assemblePhiLinear p c) ⟨hinj, hsurj⟩) := rfl
end Algebra

section OriginalDomainAssembly
variable {R : Type uR} {E : Type uE} {Z0 : Type uZ0} {Z1 : Type uZ1}
  [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup Z0] [Module R Z0]
  [AddCommGroup Z1] [Module R Z1]

/-- The final carrier is the ORIGINAL domain kernel; sector maps live in E. -/
def assembleDomainKernelEquiv (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
    (hidem : ∀ x : E, P (P x) = P x)
    (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker)
    (e0 : scalarSector T P ≃ₗ[R] Z0)
    (e1 : oneFormSector T P ≃ₗ[R] Z1) :
    T.toFun.ker ≃ₗ[R] (Z0 × Z1) :=
  (domainKernelEquiv T).trans
    ((kernelSectorEquiv T P hidem hpres).trans (e0.prodCongr e1))

theorem assembleDomainKernelEquiv_whole_value_rfl :
    @assembleDomainKernelEquiv R E Z0 Z1 _ _ _ _ _ _ _ =
      (fun (T : E →ₗ.[R] E) (P : E →ₗ[R] E)
        (hidem : ∀ x : E, P (P x) = P x)
        (hpres : ∀ x : E, x ∈ T.ker → P x ∈ T.ker)
        (e0 : scalarSector T P ≃ₗ[R] Z0)
        (e1 : oneFormSector T P ≃ₗ[R] Z1) =>
        (domainKernelEquiv T).trans
          ((kernelSectorEquiv T P hidem hpres).trans (e0.prodCongr e1))) := rfl
end OriginalDomainAssembly

/-- Exact meridian membership comes from the SAME actual family in Realizes.
The based radial meridian data are outputs of the original geometry dictionary,
not extra assumptions in the eventual original endpoint theorem. -/
private theorem actual_realizes_has_zero_meridional_restriction
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (hgeometry : fixedGeometry K z0 Rgeom S D)
    (hframes : fixedFrames K A hA hreg hflat b S D Bframe)
    (hnu : 0 < nu)
    (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (rA : ℝ) (hrA : 0 < rA)
    (hcollar : NativeCollarNormalForm K A omega beta rA) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
        boundaryMatrixModule, boundaryMatrixTopology] using hreg
    ∀ (u : H K nu) (c : ComplementOriginalNativeDeRhamH1 K A hA hAr),
      realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe u c →
      ∀ (rgeo : ℝ) (hrgeo : 0 < rgeo) (hrgeoTube : rgeo < KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K)
        (sgeo : Circle)
        (eta : Path.Homotopic.Quotient b
          (radialMeridianCircleMap K rgeo hrgeo hrgeoTube sgeo 1)),
        originalNativeMeridionalRestriction K A hA hAr hflat b
          (actualComplementReferencePaths K b)
          (basedRadialMeridian K b rgeo hrgeo hrgeoTube sgeo eta) c = 0 := by
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
      boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  dsimp only
  intro u c hreal rgeo hrgeo hrgeoTube sgeo eta
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let E0 := complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0
  rcases hreal with ⟨N, hN, hNW, Q, hQ, hmean, qhat, hAE, hshift, hclass⟩
  let F : WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N :=
    ⟨Q, ⟨qhat, hQ, hAE, hshift⟩⟩
  have hFclass : familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N F = c := by
    apply E0.injective
    change E0 (E0.symm (groupCohomology.H1π (adjointRep rho)
      (primitiveMonodromyCocycle D P0 rho qhat hshift))) = E0 c
    rw [E0.apply_symm_apply]
    exact hclass.symm
  have hm :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelResidueAndPrimitive.actual_weak_family_class_has_zero_native_meridian_restriction
      K nu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes hnu
      omega beta hbeta rA hrA hcollar N hN F rgeo hrgeo hrgeoTube sgeo eta
  simpa only [hFclass] using hm

/-- AE replacement stays in the SAME native Hilbert L2 carrier. -/
private theorem nativeMemL2_of_native_ae
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (N M : NativeField K) (hN : NativeMemL2 K nu z0 N)
    (hNM : ∀ᵐ p ∂patchedConeMeasure K nu, N p = M p) :
    NativeMemL2 K nu z0 M := by
  have hcoords : fieldCoordinates K nu z0 N =ᵐ[patchedConeMeasure K nu]
      fieldCoordinates K nu z0 M := by
    filter_upwards [hNM] with p hp
    exact congrArg (fiberCoordinates K nu z0 p) hp
  exact (memLp_congr_ae hcoords).mp hN

/-- The class-zero argument uses only the scalar L2 output of KM4 and the
actual compact-core closure theorem KM6. The scalar f has no minimal-domain
assumption. This is an internal actual-hypothesis lemma, not a new input to
originalPhi. Its Realizes witness is supplied by Constructor's full certificate. -/
private theorem actual_oneForm_zero_of_zero_original_class
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
    (hgeometry : fixedGeometry K z0 Rgeom S D)
    (hframes : fixedFrames K A hA hreg hflat b S D Bframe)
    (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (rA : ℝ) (hrA : 0 < rA)
    (hcollar : NativeCollarNormalForm K A omega beta rA)
    (w : oneFormSector (minimalHessian K hnu z0 A hA hreg)
      (scalarProjectionH K nu).toLinearMap)
    (hzeroClass : realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
      (w : H K nu) 0) : w = 0 := by
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
      boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let E0 := complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0
  rcases hzeroClass with ⟨N, hN, hNW, Q, hQ, hmean, qhat, hAE, hshift, hclass⟩
  let F : WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N :=
    ⟨Q, ⟨qhat, hQ, hAE, hshift⟩⟩
  have hFclass : familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N F = 0 := by
    apply E0.injective
    change E0 (E0.symm (groupCohomology.H1π (adjointRep rho)
      (primitiveMonodromyCocycle D P0 rho qhat hshift))) = E0 0
    rw [E0.apply_symm_apply]
    exact hclass.symm
  obtain ⟨f, hfLocal⟩ :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstruction.actual_class_zero_global_localPotential
      K nu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes hnu N hN F hFclass
  obtain ⟨hf, hphysical⟩ :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelResidueAndPrimitive.given_actual_local_potential_is_same_native_L2_and_physical_gradient
      K nu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hnu
      omega beta hbeta rA hrA hcollar N hN f hfLocal
  let a : ∀ p : Complement K, NativeOneForm K p := fun p => (N p).2
  let Na : NativeField K := kphi_scalar_native_oneform K a
  have hNaN : ∀ᵐ p ∂patchedConeMeasure K nu, Na p = N p := by
    filter_upwards [hNW.2.1] with p hp
    apply Prod.ext
    · exact hp.symm
    · rfl
  have hNa : NativeMemL2 K nu z0 Na :=
    nativeMemL2_of_native_ae K nu z0 N Na hN (hNaN.mono (fun p hp => hp.symm))
  have hNaH : toH K nu z0 Na hNa = (w : H K nu) := by
    have hsame : toH K nu z0 Na hNa = toH K nu z0 N hN :=
      (toH_eq_iff K hnu.ne' z0 Na N hNa hN).mpr hNaN
    have hwP : scalarProjectionH K nu (w : H K nu) = 0 := w.property.2
    exact hsame.trans (by simpa only [hwP, sub_zero] using hNW.1)
  have hwGraph : ((w : H K nu), 0) ∈
      (minimalHessian K hnu z0 A hA hreg).graph :=
    (partial_kernel_iff_zero_graph _ _).mp w.property.1
  have haGraph : (toH K nu z0 Na hNa, 0) ∈
      (minimalHessian K hnu z0 A hA hAr).graph := by
    simpa only [hNaH] using hwGraph
  have hzero : toH K nu z0 Na hNa = 0 :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelMeasure.km_minimal_zero_graph_of_L2_weak_gradient
      K hnu z0 A hA hAr f a hf hNa hphysical haGraph
  apply Subtype.ext
  exact hNaH.symm.trans hzero

private theorem pathChoice_refinement_H1
    {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {ι κ : Type*} {b : X}
    (D : SimplyConnectedOpenCover X ι) (C : SimplyConnectedOpenCover X κ)
    (pD p0 : (x : X) → Path.Homotopic.Quotient b x)
    (ρ : FundamentalGroup X b →* SU2)
    (a : ι → κ) (hsub : ∀ i, D.baseSet i ⊆ C.baseSet (a i))
    (B : ι → SU2) (qD : ι → X → su2) (q0 : κ → X → su2)
    (hD : ∀ i j, IsLocallyConstant
      (fun x : ↥(D.baseSet i ∩ D.baseSet j) =>
        primitiveShift (adjointBundleCore D pD ρ) qD i j x.val))
    (h0 : ∀ i j, IsLocallyConstant
      (fun x : ↥(C.baseSet i ∩ C.baseSet j) =>
        primitiveShift (adjointBundleCore C p0 ρ) q0 i j x.val))
    (hq : ∀ i x, x ∈ D.baseSet i →
      qD i x = adjointLinear (B i) (q0 (a i) x))
    (hT : ∀ i j x, x ∈ D.baseSet i ∩ D.baseSet j → ∀ v : su2,
      adjointLinear (B j)⁻¹ ((adjointBundleCore D pD ρ).coordChange i j x v) =
        (adjointBundleCore C p0 ρ).coordChange (a i) (a j) x
          (adjointLinear (B i)⁻¹ v))
    (hbase : ∀ v : su2,
      (adjointBundleCore C p0 ρ).coordChange (a (D.indexAt b)) (C.indexAt b) b
        (adjointLinear (B (D.indexAt b))⁻¹
          (adjointLinear ((ρ (bundlePathFrame D pD b))⁻¹) v)) =
      adjointLinear ((ρ (bundlePathFrame C p0 b))⁻¹) v) :
    groupCohomology.H1π (adjointRep ρ)
        (primitiveMonodromyCocycle D pD ρ qD hD) =
      groupCohomology.H1π (adjointRep ρ)
        (primitiveMonodromyCocycle C p0 ρ q0 h0) := by
  classical
  let ZD := adjointBundleCore D pD ρ
  let Z0 := adjointBundleCore C p0 ρ
  let AD := adjointPrimitiveCore D pD ρ qD hD
  let A0 := adjointPrimitiveCore C p0 ρ q0 h0
  let φ : X → su2 → su2 := fun x v =>
    Z0.coordChange (a (D.indexAt x)) (C.indexAt x) x
        (adjointLinear (B (D.indexAt x))⁻¹ v) -
      primitiveShift Z0 q0 (a (D.indexAt x)) (C.indexAt x) x
  let Φ : AD.TotalSpace → A0.TotalSpace :=
    fun e => ⟨e.proj, ⟨φ e.proj e.snd.value⟩⟩
  have hchart (e : AD.TotalSpace) (i : ι) (j : κ)
      (hi : e.proj ∈ D.baseSet i) (hj : e.proj ∈ C.baseSet j) :
      ((A0.localTriv j (Φ e)).2).value =
        Z0.coordChange (a i) j e.proj
          (adjointLinear (B i)⁻¹ (((AD.localTriv i e).2).value)) -
        primitiveShift Z0 q0 (a i) j e.proj := by
    let x := e.proj
    let k := D.indexAt x
    let l := C.indexAt x
    have hk : x ∈ D.baseSet k := D.mem_baseSet_at x
    have hl : x ∈ C.baseSet l := C.mem_baseSet_at x
    have hak : x ∈ C.baseSet (a k) := hsub k hk
    have hai : x ∈ C.baseSet (a i) := hsub i hi
    have hc0 (v : su2) :
        Z0.coordChange l j x (Z0.coordChange (a k) l x v) =
          Z0.coordChange (a k) j x v :=
      Z0.coordChange_comp (a k) l j x ⟨⟨hak, hl⟩, hj⟩ v
    have hc1 (v : su2) :
        Z0.coordChange (a i) j x (Z0.coordChange (a k) (a i) x v) =
          Z0.coordChange (a k) j x v :=
      Z0.coordChange_comp (a k) (a i) j x ⟨⟨hak, hai⟩, hj⟩ v
    have hlocal :
        adjointLinear (B i)⁻¹ (((AD.localTriv i e).2).value) =
          Z0.coordChange (a k) (a i) x
            (adjointLinear (B k)⁻¹ e.snd.value + q0 (a k) x) - q0 (a i) x := by
      change adjointLinear (B i)⁻¹
          (ZD.coordChange k i x e.snd.value -
            (qD i x - ZD.coordChange k i x (qD k x))) = _
      rw [map_sub, map_sub, hT k i x ⟨hk, hi⟩,
        hT k i x ⟨hk, hi⟩, hq i x hi, hq k x hk,
        adjointLinear_inv_apply_cancel, adjointLinear_inv_apply_cancel,
        map_add]
      abel
    rw [hlocal]
    change
      Z0.coordChange l j x
          (Z0.coordChange (a k) l x (adjointLinear (B k)⁻¹ e.snd.value) -
            (q0 l x - Z0.coordChange (a k) l x (q0 (a k) x))) -
          (q0 j x - Z0.coordChange l j x (q0 l x)) =
        Z0.coordChange (a i) j x
          (Z0.coordChange (a k) (a i) x
              (adjointLinear (B k)⁻¹ e.snd.value + q0 (a k) x) -
            q0 (a i) x) -
          (q0 j x - Z0.coordChange (a i) j x (q0 (a i) x))
    simp only [map_sub, map_add, hc0, hc1]
    abel
  have hcurve {Y : Type} [TopologicalSpace Y] (f : Y → AD.TotalSpace)
      (hf : Continuous f) (hπ : Continuous (fun y => (f y).proj)) :
      Continuous (fun y => Φ (f y)) := by
    apply continuous_discreteCurve_of_local_germs A0
      (fun y => Φ (f y)) hπ
    intro y j hyj
    change (f y).proj ∈ C.baseSet j at hyj
    let i := D.indexAt (f y).proj
    have hyi : (f y).proj ∈ D.baseSet i := D.mem_baseSet_at (f y).proj
    have hyai : (f y).proj ∈ C.baseSet (a i) := hsub i hyi
    have hnearD : ∀ᶠ z in 𝓝 y, (f z).proj ∈ D.baseSet i :=
      hπ.continuousAt.preimage_mem_nhds ((D.isOpen_baseSet i).mem_nhds hyi)
    have hnearC : ∀ᶠ z in 𝓝 y, (f z).proj ∈ C.baseSet j :=
      hπ.continuousAt.preimage_mem_nhds ((C.isOpen_baseSet j).mem_nhds hyj)
    have hcoord := discreteCurve_local_germ AD f hf y i hyi
    have hTnear :
        ∀ᶠ x in 𝓝 ((f y).proj),
          Z0.coordChange (a i) j x = Z0.coordChange (a i) j (f y).proj :=
      adjointTransition_eventually_eq C p0 ρ (a i) j ⟨hyai, hyj⟩
    have hcnear :
        ∀ᶠ x in 𝓝 ((f y).proj),
          primitiveShift Z0 q0 (a i) j x =
            primitiveShift Z0 q0 (a i) j (f y).proj :=
      locallyConstant_open_germ
        ((C.isOpen_baseSet (a i)).inter (C.isOpen_baseSet j))
        (primitiveShift Z0 q0 (a i) j) (h0 (a i) j) ⟨hyai, hyj⟩
    have ht := hπ.continuousAt.tendsto.eventually hTnear
    have hc := hπ.continuousAt.tendsto.eventually hcnear
    filter_upwards [hnearD, hnearC, hcoord, ht, hc] with z hzD hzC hzv hzT hzc
    apply DiscretePrimitiveFiber.ext
    rw [hchart (f z) i j hzD hzC, hchart (f y) i j hyi hyj,
      hzT, hzc, hzv]
  have hnatPath {x z : X} (γ : Path x z) (v : su2) :
      φ z (discreteMonodromyValue AD ⟦γ⟧ v) =
        discreteMonodromyValue A0 ⟦γ⟧ (φ x v) := by
    have hπ : Continuous (fun t => (discretePathLift AD γ v t).proj) := by
      convert γ.continuous using 1
      funext t
      exact discretePathLift_projection AD γ v t
    have hcont : Continuous (fun t => Φ (discretePathLift AD γ v t)) :=
      hcurve (discretePathLift AD γ v) (discretePathLift AD γ v).continuous hπ
    have hproj (t : ↥(_root_.unitInterval)) :
        (Φ (discretePathLift AD γ v t)).proj = γ t :=
      discretePathLift_projection AD γ v t
    have hzero : Φ (discretePathLift AD γ v 0) =
        (discreteFiberPoint A0 x (φ x v)).val := by
      rw [discretePathLift_zero]
      rfl
    have huniq := discretePathLift_unique A0 γ (φ x v)
      (fun t => Φ (discretePathLift AD γ v t)) hcont hproj hzero
    have hend := congrArg (fun s : ↥(_root_.unitInterval) → A0.TotalSpace =>
      discreteBundleValue A0 (s 1)) huniq
    change φ (discretePathLift AD γ v 1).proj
        (discreteBundleValue AD (discretePathLift AD γ v 1)) =
      discreteBundleValue A0 (discretePathLift A0 γ (φ x v) 1) at hend
    rw [discretePathLift_projection, γ.target] at hend
    have hAD :
        discreteMonodromyValue AD ⟦γ⟧ v =
          discreteBundleValue AD (discretePathLift AD γ v 1) := by
      rfl
    have hA0 :
        discreteMonodromyValue A0 ⟦γ⟧ (φ x v) =
          discreteBundleValue A0 (discretePathLift A0 γ (φ x v) 1) := by
      rfl
    calc
      φ z (discreteMonodromyValue AD ⟦γ⟧ v) =
          φ z (discreteBundleValue AD (discretePathLift AD γ v 1)) :=
        congrArg (φ z) hAD
      _ = discreteBundleValue A0 (discretePathLift A0 γ (φ x v) 1) := hend
      _ = discreteMonodromyValue A0 ⟦γ⟧ (φ x v) := hA0.symm
  have hnat {x z : X} (γ : Path.Homotopic.Quotient x z) (v : su2) :
      φ z (discreteMonodromyValue AD γ v) =
        discreteMonodromyValue A0 γ (φ x v) := by
    induction γ using Path.Homotopic.Quotient.ind with
    | mk γ => exact hnatPath γ v
  let SD : SU2 := (ρ (bundlePathFrame D pD b))⁻¹
  let S0 : SU2 := (ρ (bundlePathFrame C p0 b))⁻¹
  let h : su2 := -primitiveShift Z0 q0 (a (D.indexAt b)) (C.indexAt b) b
  let t : su2 := adjointLinear S0⁻¹ h
  have hφ (v : su2) :
      φ b (adjointLinear SD v) = adjointLinear S0 (v + t) := by
    have hb := hbase v
    change
      Z0.coordChange (a (D.indexAt b)) (C.indexAt b) b
        (adjointLinear (B (D.indexAt b))⁻¹ (adjointLinear SD v)) =
        adjointLinear S0 v at hb
    change
      Z0.coordChange (a (D.indexAt b)) (C.indexAt b) b
          (adjointLinear (B (D.indexAt b))⁻¹ (adjointLinear SD v)) -
        primitiveShift Z0 q0 (a (D.indexAt b)) (C.indexAt b) b =
      adjointLinear S0 (v + t)
    rw [hb, map_add]
    change adjointLinear S0 v + h =
      adjointLinear S0 v + adjointLinear S0 (adjointLinear S0⁻¹ h)
    rw [adjointLinear_apply_inv_cancel]
  have hφall (v : su2) :
      adjointLinear S0⁻¹ (φ b v) = adjointLinear SD⁻¹ v + t := by
    have he := hφ (adjointLinear SD⁻¹ v)
    rw [adjointLinear_apply_inv_cancel] at he
    rw [he, adjointLinear_inv_apply_cancel]
  have hframed (γ : FundamentalGroup X b) (v : su2) :
      framedPrimitiveMonodromy D pD ρ qD hD γ v + t =
        framedPrimitiveMonodromy C p0 ρ q0 h0 γ (v + t) := by
    have he := congrArg (adjointLinear S0⁻¹)
      (hnat γ (adjointLinear SD v))
    rw [hφall, hφ] at he
    simpa only [framedPrimitiveMonodromy, primitiveMonodromy,
      representationBaseFrame, SD, S0, AD, A0] using he
  let zD := primitiveMonodromyCocycle D pD ρ qD hD
  let z0 := primitiveMonodromyCocycle C p0 ρ q0 h0
  have hdiff (γ : FundamentalGroup X b) :
      adjointLinear (ρ γ) t - t = zD γ - z0 γ := by
    have hleft : zD γ + t =
        framedPrimitiveMonodromy C p0 ρ q0 h0 γ t := by
      have hzD : zD γ =
          framedPrimitiveMonodromy D pD ρ qD hD γ (0 : su2) := by
        rfl
      calc
        zD γ + t =
            framedPrimitiveMonodromy D pD ρ qD hD γ (0 : su2) + t :=
          congrArg (fun w : su2 => w + t) hzD
        _ = framedPrimitiveMonodromy C p0 ρ q0 h0 γ ((0 : su2) + t) :=
          hframed γ (0 : su2)
        _ = framedPrimitiveMonodromy C p0 ρ q0 h0 γ t :=
          congrArg (fun w : su2 =>
            framedPrimitiveMonodromy C p0 ρ q0 h0 γ w) (zero_add t)
    have hright : framedPrimitiveMonodromy C p0 ρ q0 h0 γ t =
        adjointLinear (ρ γ) t + z0 γ := by
      have hz0 : z0 γ =
          framedPrimitiveMonodromy C p0 ρ q0 h0 γ (0 : su2) := by
        rfl
      have ha : framedPrimitiveMonodromy C p0 ρ q0 h0 γ t =
          adjointLinear (ρ γ) t +
            framedPrimitiveMonodromy C p0 ρ q0 h0 γ (0 : su2) :=
        _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.framedPrimitiveMonodromy_affine
          C p0 ρ q0 h0 γ t
      exact ha.trans
        (congrArg (fun w : su2 => adjointLinear (ρ γ) t + w) hz0.symm)
    have he : zD γ + t = adjointLinear (ρ γ) t + z0 γ :=
      hleft.trans hright
    calc
      adjointLinear (ρ γ) t - t =
          (adjointLinear (ρ γ) t + z0 γ) - (z0 γ + t) := by abel
      _ = (zD γ + t) - (z0 γ + t) := by rw [← he]
      _ = zD γ - z0 γ := by abel
  have hzero :
      groupCohomology.H1π (adjointRep ρ) (zD - z0) = 0 := by
    apply (groupCohomology.H1π_eq_zero_iff _).mpr
    refine ⟨t, funext fun γ => ?_⟩
    change adjointLinear (ρ γ) t - t = zD γ - z0 γ
    exact hdiff γ
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

/- Shared-anchor support: these hypotheses are the SAME original actual flat
transport data, not additional analytic providers. -/
section PathChoiceSharedAnchor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [LocallyPathConnectedSpace M]
  {ι κ : Type*} (Cpar : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
  (hU : ∀ i x, x ∈ Cpar.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ Cpar.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))
  (D : SimplyConnectedOpenCover M κ) {b : M}

private def pathChoice_rightFactor
    (p q : (x : M) → Path.Homotopic.Quotient b x) (i : κ) : SU2 :=
  let c : M := (D.simplyConnected i).nonempty.choose
  (parallelFrameTransport Cpar A U hU hPDE (p c))⁻¹ *
    parallelFrameTransport Cpar A U hU hPDE (q c)

private theorem pathChoice_frame_right
    (p q : (x : M) → Path.Homotopic.Quotient b x)
    (i : κ) {x : M} (hx : x ∈ D.baseSet i) :
    transportedLocalFrame Cpar A U hU hPDE D q i x =
      transportedLocalFrame Cpar A U hU hPDE D p i x *
        pathChoice_rightFactor Cpar A U hU hPDE D p q i := by
  classical
  unfold transportedLocalFrame pathChoice_rightFactor
  rw [localFrameAt_of_mem q (D.simplyConnected i) hx,
    localFrameAt_of_mem p (D.simplyConnected i) hx]
  simp only [localPathFrame, parallelFrameTransport_trans,
    mul_assoc, mul_inv_cancel_left]

private theorem pathChoice_factor_transition
    (p q : (x : M) → Path.Homotopic.Quotient b x)
    (i j : κ) (x : M) (hx : x ∈ D.baseSet i ∩ D.baseSet j)
    (v : su2) :
    let ρ := parallelFrameHolonomy Cpar A U hU hPDE b
    adjointLinear (pathChoice_rightFactor Cpar A U hU hPDE D p q j)⁻¹
        ((adjointBundleCore D p ρ).coordChange i j x v) =
      (adjointBundleCore D q ρ).coordChange i j x
        (adjointLinear (pathChoice_rightFactor Cpar A U hU hPDE D p q i)⁻¹ v) := by
  dsimp only
  let ρ := parallelFrameHolonomy Cpar A U hU hPDE b
  let Rp := transportedLocalFrame Cpar A U hU hPDE D p
  let Rq := transportedLocalFrame Cpar A U hU hPDE D q
  let B := pathChoice_rightFactor Cpar A U hU hPDE D p q
  have hi : Rq i x = Rp i x * B i :=
    pathChoice_frame_right Cpar A U hU hPDE D p q i hx.1
  have hj : Rq j x = Rp j x * B j :=
    pathChoice_frame_right Cpar A U hU hPDE D p q j hx.2
  have hp := transportedLocalFrame_representationTransition Cpar A U hU hPDE D p i j x
  have hq := transportedLocalFrame_representationTransition Cpar A U hU hPDE D q i j x
  have hg :
      (B j)⁻¹ * representationTransition D p ρ i j x =
        representationTransition D q ρ i j x * (B i)⁻¹ := by
    rw [hp, hq]
    change (B j)⁻¹ * ((Rp j x)⁻¹ * Rp i x) =
      (Rq j x)⁻¹ * Rq i x * (B i)⁻¹
    rw [hi, hj]
    simp only [mul_inv_rev, mul_assoc, mul_inv_cancel, mul_one]
  change
    adjointLinear (B j)⁻¹ (adjointLinear (representationTransition D p ρ i j x) v) =
      adjointLinear (representationTransition D q ρ i j x) (adjointLinear (B i)⁻¹ v)
  simpa only [adjointLinear_mul, Module.End.mul_apply] using
    congrArg (fun g : SU2 => adjointLinear g v) hg

private theorem pathChoice_factor_base
    (p q : (x : M) → Path.Homotopic.Quotient b x) (v : su2) :
    let ρ := parallelFrameHolonomy Cpar A U hU hPDE b
    let i := D.indexAt b
    (adjointBundleCore D q ρ).coordChange i i b
      (adjointLinear (pathChoice_rightFactor Cpar A U hU hPDE D p q i)⁻¹
        (adjointLinear ((ρ (bundlePathFrame D p b))⁻¹) v)) =
      adjointLinear ((ρ (bundlePathFrame D q b))⁻¹) v := by
  dsimp only
  let ρ := parallelFrameHolonomy Cpar A U hU hPDE b
  let i := D.indexAt b
  let Rp := transportedLocalFrame Cpar A U hU hPDE D p
  let Rq := transportedLocalFrame Cpar A U hU hPDE D q
  let B := pathChoice_rightFactor Cpar A U hU hPDE D p q
  have hr : Rq i b = Rp i b * B i :=
    pathChoice_frame_right Cpar A U hU hPDE D p q i (D.mem_baseSet_at b)
  have hp : ρ (bundlePathFrame D p b) = Rp i b := rfl
  have hq : ρ (bundlePathFrame D q b) = Rq i b := rfl
  have hg : (B i)⁻¹ * (ρ (bundlePathFrame D p b))⁻¹ =
      (ρ (bundlePathFrame D q b))⁻¹ := by
    rw [hp, hq, hr]
    simp only [mul_inv_rev]
  change
    adjointTransition D q ρ i i b
      (adjointLinear (B i)⁻¹ (adjointLinear ((ρ (bundlePathFrame D p b))⁻¹) v)) =
      adjointLinear ((ρ (bundlePathFrame D q b))⁻¹) v
  rw [adjointTransition_self]
  simpa only [adjointLinear_mul, Module.End.mul_apply] using
    congrArg (fun g : SU2 => adjointLinear g v) hg

variable [FiniteDimensional ℝ E]

private theorem pathChoice_inverseForm_coordinate
    (p : (x : M) → Path.Homotopic.Quotient b x)
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] su2)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : κ) (φ : V → M) (x v : V) :
    coordinateBundleForm 𝓘(ℝ, E)
      (adjointBundleCore D p (parallelFrameHolonomy Cpar A U hU hPDE b)) i
      (reconstructedAdjointInverseForm Cpar A U hU hPDE D p B) φ x v =
    adjointLinear ((transportedLocalFrame Cpar A U hU hPDE D p i (φ x))⁻¹)
      (B (φ x)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) φ x ((NormedSpace.fromTangentSpace x).symm v))) := by
  let w := B (φ x)
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) φ x ((NormedSpace.fromTangentSpace x).symm v))
  have h := reconstructedAdjointInverseSection_local Cpar A U hU hPDE D p
    (fun _ : M => w) i (φ x)
  change
    (adjointBundleCore D p (parallelFrameHolonomy Cpar A U hU hPDE b)).coordChange
      ((adjointBundleCore D p (parallelFrameHolonomy Cpar A U hU hPDE b)).indexAt (φ x))
      i (φ x) (reconstructedAdjointInverse Cpar A U hU hPDE D p (φ x) w) =
        adjointLinear ((transportedLocalFrame Cpar A U hU hPDE D p i (φ x))⁻¹) w
  simpa only [sectionCoordinate_apply, reconstructedAdjointInverseSection] using h

end PathChoiceSharedAnchor

/- An arbitrary value CLM commutes with the actual segment integral.
Only equality on the convex chart target is needed. -/
private theorem pathChoice_segmentPrimitive_congr_map
    {V E F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set V} (hS : Convex ℝ S)
    (L : E →L[ℝ] F)
    (formP : V → V →L[ℝ] F) (formQ : V → V →L[ℝ] E)
    (hfQ : ContinuousOn formQ S)
    (hPQ : ∀ y ∈ S, formP y = L.comp (formQ y))
    {a x : V} (ha : a ∈ S) (hx : x ∈ S) :
    segmentPrimitive formP a x = L (segmentPrimitive formQ a x) := by
  have hi : IntervalIntegrable
      (fun t : ℝ => formQ (AffineMap.lineMap a x t) (x - a)) volume 0 1 :=
    curveIntegrable_segment.mp (segmentPrimitive_integrable hS formQ hfQ ha hx)
  simp only [segmentPrimitive, curveIntegral_segment]
  calc
    (∫ t in (0 : ℝ)..1, formP (AffineMap.lineMap a x t) (x - a)) =
        ∫ t in (0 : ℝ)..1, L (formQ (AffineMap.lineMap a x t) (x - a)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      change formP (AffineMap.lineMap a x t) (x - a) =
        L (formQ (AffineMap.lineMap a x t) (x - a))
      rw [hPQ _ (hS.mapsTo_lineMap ha hx ht)]
      rfl
    _ = L (∫ t in (0 : ℝ)..1, formQ (AffineMap.lineMap a x t) (x - a)) :=
      L.intervalIntegral_comp_comm hi

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/- Actual original-map instantiation. Every input below is an original datum;
all hq/hT/hbase inputs to the generic comparison are proved locally. -/
private theorem originalDeRhamToGroupH1_pathChoice
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x v, A x v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ x, complementCurvature K A x = 0)
    (b : Complement K)
    (p q : (x : Complement K) → Path.Homotopic.Quotient b x) :
    complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p =
      complementOriginalDeRhamToGroupH1 K A hA hreg hflat b q := by
  classical
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let Cpar := complementParallelCover K A hA hreg hflat
  let U := complementParallelFrame K A hA hreg hflat
  let hU := complementParallelFrame_mdifferentiableAt K A hA hreg hflat
  let hPDE := complementParallelFrame_mvfderiv K A hA hreg hflat
  let C := complementSimplyConnectedOpenCover K
  let ρ := complementFlatHolonomy K A hA hreg hflat b
  let R (r : (x : Complement K) → Path.Homotopic.Quotient b x) :=
    transportedLocalFrame Cpar A U hU hPDE C r
  let F := pathChoice_rightFactor Cpar A U hU hPDE C p q
  apply LinearMap.ext
  intro c
  refine Submodule.Quotient.induction_on
    (complementOriginalExactOneForms K A hA hreg) c ?_
  intro B
  let α (r : (x : Complement K) → Path.Homotopic.Quotient b x) :=
    (complementClosedReconstruction K A hA hreg hflat b r).symm B
  let rawForm (r : (x : Complement K) → Path.Homotopic.Quotient b x) :=
    @ContMDiffSection.toFun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (α r).val
  let rawSmooth (r : (x : Complement K) → Path.Homotopic.Quotient b x) :=
    @ContMDiffSection.contMDiff_toFun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (α r).val

  let Z (r : (x : Complement K) → Path.Homotopic.Quotient b x) :=
    adjointBundleCore C r ρ
  let φ (i : Complement K) := (complementFlatChart K i).symm
  let coordForm (r : (x : Complement K) → Path.Homotopic.Quotient b x)
      (i : Complement K) : ComplementCoordinates → ComplementCoordinates →L[ℝ] su2 :=
    coordinateBundleForm (𝓡 3) (Z r) i (rawForm r) (φ i)
  let uP := fun i => complementPrimitiveFunction K b p ρ i (rawForm p)
  let uQ := fun i => complementPrimitiveFunction K b q ρ i (rawForm q)
  have hraw (r : (x : Complement K) → Path.Homotopic.Quotient b x) :
      (⇑((α r).val)) = rawForm r := by
    funext x
    rfl
  have hshiftP : ∀ i j : Complement K, IsLocallyConstant
      (fun x : ↥((Z p).baseSet i ∩ (Z p).baseSet j) =>
        primitiveShift (Z p) uP i j x.val) := by
    intro i j
    have hs := complementClosedOneForm_shift K b p ρ (α p) i j
    rw [hraw p] at hs
    simpa only [Z, C, uP, complementAdjointBundleCore] using hs
  have hshiftQ : ∀ i j : Complement K, IsLocallyConstant
      (fun x : ↥((Z q).baseSet i ∩ (Z q).baseSet j) =>
        primitiveShift (Z q) uQ i j x.val) := by
    intro i j
    have hs := complementClosedOneForm_shift K b q ρ (α q) i j
    rw [hraw q] at hs
    simpa only [Z, C, uQ, complementAdjointBundleCore] using hs
  have hcoord (r : (x : Complement K) → Path.Homotopic.Quotient b x)
      (i : Complement K) (y v : ComplementCoordinates) :
      coordForm r i y v =
        adjointLinear ((R r i (φ i y))⁻¹)
          (B.val (φ i y)
            (mfderiv (𝓡 3) (𝓡 3) (φ i) y
              ((NormedSpace.fromTangentSpace y).symm v))) := by
    have hα : (fun x => rawForm r x) =
        reconstructedAdjointInverseForm Cpar A U hU hPDE C r B.val := by
      funext x
      exact congrArg (fun s : ComplementSmoothOneForms K b r ρ => (@ContMDiffSection.toFun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s) x)
        (complementClosedReconstruction_symm_apply K A hA hreg hflat b r B)
    change coordinateBundleForm (𝓡 3) (Z r) i
      (fun x => rawForm r x) (φ i) y v = _
    rw [hα]
    exact pathChoice_inverseForm_coordinate Cpar A U hU hPDE C r B.val i (φ i) y v
  have hω (i : Complement K) (y : ComplementCoordinates)
      (hy : y ∈ (complementFlatChart K i).target) :
      coordForm p i y = (adjointLinear (F i)).toContinuousLinearMap.comp (coordForm q i y) := by
    have hmem : φ i y ∈ C.baseSet i := (complementFlatChart K i).map_target hy
    have hR : R q i (φ i y) = R p i (φ i y) * F i :=
      pathChoice_frame_right Cpar A U hU hPDE C p q i hmem
    apply ContinuousLinearMap.ext
    intro v
    rw [hcoord p i y v, ContinuousLinearMap.comp_apply, hcoord q i y v]
    change adjointLinear ((R p i (φ i y))⁻¹) _ =
      (adjointLinear (F i) * adjointLinear ((R q i (φ i y))⁻¹)) _
    rw [← adjointLinear_mul, hR, mul_inv_rev, mul_inv_cancel_left]
  have hprimitive (i : Complement K) (x : Complement K) (hx : x ∈ C.baseSet i) :
      uP i x = adjointLinear (F i) (uQ i x) := by
    have hfQ : ContinuousOn (coordForm q i) (complementFlatChart K i).target := by
      exact (complementCoordinateForm_contDiffOn_of_smoothHom K b q ρ
        (rawForm q) (rawSmooth q) i).continuousOn
    exact pathChoice_segmentPrimitive_congr_map
      (complementFlatChart_target_convex K i) (adjointLinear (F i)).toContinuousLinearMap
      (coordForm p i) (coordForm q i) hfQ (hω i)
      (complementFlatChart_center_mem K i) ((complementFlatChart K i).map_source hx)
  have hclasses : complementClosedFormH1 K b p ρ (α p) =
      complementClosedFormH1 K b q ρ (α q) := by
    change groupCohomology.H1π (adjointRep ρ)
        (primitiveMonodromyCocycle C p ρ uP hshiftP) =
      groupCohomology.H1π (adjointRep ρ)
        (primitiveMonodromyCocycle C q ρ uQ hshiftQ)
    exact pathChoice_refinement_H1 C C p q ρ (fun i => i) (fun _ _ hx => hx)
      F uP uQ hshiftP hshiftQ hprimitive
      (fun i j x hx v => pathChoice_factor_transition Cpar A U hU hPDE C p q i j x hx v)
      (fun v => pathChoice_factor_base Cpar A U hU hPDE C p q v)
  -- Quotient.equiv's inverse is the quotient map of closedReconstruction.symm.
  -- Evaluation on this mkQ B is therefore the literal closed-form obstruction.
  change complementClosedFormH1 K b p ρ (α p) =
    complementClosedFormH1 K b q ρ (α q)
  exact hclasses

/-- Once the finite based path dictionary has been PROVED, its full-map
identity transports the SAME original quotient inverse class. This helper never
asserts equality of the two path families. -/
private theorem meridional_inverse_class_change_paths
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (p q : (x : Complement K) → Path.Homotopic.Quotient b x)
    (mu : FundamentalGroup (Complement K) b)
    (hmap : complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p =
      complementOriginalDeRhamToGroupH1 K A hA hreg hflat b q)
    (c : meridionalH1Image (complementFlatHolonomy K A hA hreg hflat b) mu) :
    ((originalNativeMeridionalDeRhamEquiv K A hA hreg hflat b p mu).symm c).val =
      ((originalNativeMeridionalDeRhamEquiv K A hA hreg hflat b q mu).symm c).val := by
  let ep := originalNativeMeridionalDeRhamEquiv K A hA hreg hflat b p mu
  let eq := originalNativeMeridionalDeRhamEquiv K A hA hreg hflat b q mu
  apply complementOriginalDeRhamToGroupH1_injective K A hA hreg hflat b p
  have hp := congrArg Subtype.val (ep.apply_symm_apply c)
  have hq := congrArg Subtype.val (eq.apply_symm_apply c)
  change complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p
    (ep.symm c).val = c.val at hp
  change complementOriginalDeRhamToGroupH1 K A hA hreg hflat b q
    (eq.symm c).val = c.val at hq
  calc
    complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p
        (ep.symm c).val = c.val := hp
    _ = complementOriginalDeRhamToGroupH1 K A hA hreg hflat b q
        (eq.symm c).val := hq.symm
    _ = complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p
        (eq.symm c).val := (congrArg (fun f => f (eq.symm c).val) hmap).symm

/-- Project the exact qualified compact package, keeping its original class.
The only path transport used here is the separately proved full-map identity. -/
private theorem compactPackage_change_paths
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (p q : (x : Complement K) → Path.Homotopic.Quotient b x)
    (mu : FundamentalGroup (Complement K) b)
    (hmap : complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p =
      complementOriginalDeRhamToGroupH1 K A hA hreg hflat b q)
    (hcompact : ∀ c : meridionalH1Image (complementFlatHolonomy K A hA hreg hflat b) mu,
      ∃ B : complementOriginalClosedOneForms K A hA,
        let N : SmoothExtended K := originalPhysicalExtended K (B : ComplementOriginalSmoothOneForms K)
        let Bn : ConeSmoothOneForm K HilbertSU2 := N.2
        HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B.val x)) ∧
        (∀ x : Complement K, N.1 x = 0 ∧
          (show ComplementCoordinates →L[ℝ] HilbertSU2 from Bn x) =
            toActual.symm.toContinuousLinearMap.comp
              (show ComplementCoordinates →L[ℝ] su2 from B.val x)) ∧
        nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) Bn = 0 ∧
        HasCompactSupport (fieldCoordinates K nu z0 (smoothNativeField K N)) ∧
        NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (fun x => Bn x)) ∧
        (complementOriginalExactOneForms K A hA hreg).mkQ B =
          ((originalNativeMeridionalDeRhamEquiv K A hA hreg hflat b q mu).symm c).val) :
    ∀ c : meridionalH1Image (complementFlatHolonomy K A hA hreg hflat b) mu,
      ∃ B : complementOriginalClosedOneForms K A hA,
      ∃ Bn : ConeSmoothOneForm K HilbertSU2,
        nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) Bn = 0 ∧
        NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (fun x => Bn x)) ∧
        (∀ x v, toActual (Bn x v) = B.val x v) ∧
        (complementOriginalExactOneForms K A hA hreg).mkQ B =
          ((originalNativeMeridionalDeRhamEquiv K A hA hreg hflat b p mu).symm c).val := by
  intro c
  obtain ⟨B, hB⟩ := hcompact c
  dsimp only at hB
  rcases hB with ⟨hSupport, hPhysical, hClosed, hCoordinateSupport, hL2, hClass⟩
  let Bn : ConeSmoothOneForm K HilbertSU2 :=
    (originalPhysicalExtended K (B : ComplementOriginalSmoothOneForms K)).2
  refine ⟨B, Bn, hClosed, hL2, ?_, ?_⟩
  · intro x v
    have h := congrArg (fun f : ComplementCoordinates →L[ℝ] HilbertSU2 => f v)
      (hPhysical x).2
    change Bn x v = toActual.symm (B.val x v) at h
    rw [h]
    exact toActual.apply_symm_apply _
  · exact hClass.trans
      (meridional_inverse_class_change_paths K A hA hreg hflat b p q mu hmap c).symm

/-- A bounded actual-connection assembly. Its compact and harmonic arguments
are projected from the already qualified original all-three-branch suppliers;
they are not extra hypotheses of the final originalPhi endpoint. The compact
argument uses the explicit path-choice lemma still tracked in PATH_DICTIONARY.
-/
private theorem actual_phi_of_compact_harmonic
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (rA : ℝ) (hrA : 0 < rA)
    (hcollar : NativeCollarNormalForm K A omega beta rA)
    (rgeo : ℝ) (hrgeo : 0 < rgeo) (hrgeoTube : rgeo < KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K)
    (sgeo : Circle)
    (eta : Path.Homotopic.Quotient b
      (radialMeridianCircleMap K rgeo hrgeo hrgeoTube sgeo 1)) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
        boundaryMatrixModule, boundaryMatrixTopology] using hreg
    let P0 := actualComplementReferencePaths K b
    let rho := complementFlatHolonomy K A hA hAr hflat b
    let mu := basedRadialMeridian K b rgeo hrgeo hrgeoTube sgeo eta
    (∀ c : meridionalH1Image rho mu,
      ∃ B : complementOriginalClosedOneForms K A hA,
      ∃ Bn : ConeSmoothOneForm K HilbertSU2,
        nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) Bn = 0 ∧
        NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (fun p => Bn p)) ∧
        (∀ p v, toActual (Bn p v) = B.val p v) ∧
        (complementOriginalExactOneForms K A hA hAr).mkQ B =
          ((originalNativeMeridionalDeRhamEquiv K A hA hAr hflat b P0 mu).symm c).val) →
    (∀ (Bn : ConeSmoothOneForm K HilbertSU2)
      (hclosed : nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) Bn = 0)
      (hBn : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (fun p => Bn p))),
      let alpha := toH K nu z0 (kphi_scalar_native_oneform K (fun p => Bn p)) hBn
      ∃ xi h : H K nu,
        scalarProjectionH K nu h = 0 ∧
        kphi_actual_scalar_weak_gradient K hnu z0 A hA hAr xi (alpha - h) ∧
        (h, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph) →
    Nonempty ((minimalHessian K hnu z0 A hA hreg).toFun.ker ≃ₗ[ℝ]
      (groupCohomology.H0 (adjointRep rho) × meridionalH1Image rho mu)) := by
  classical
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
      boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let mu := basedRadialMeridian K b rgeo hrgeo hrgeoTube sgeo eta
  dsimp only
  intro hcompact hharmonic
  have hForward :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstruction.actual_original_forward_class
  unfold closedForwardClassGoal at hForward
  have hGoal := hForward K hnu z0 A hA hreg hflat b
  unfold forwardClassGoal at hGoal
  dsimp only at hGoal
  rcases hGoal with ⟨Rgeom, S, D, hgeometry, Bframe, hframes, L, hL⟩
  let T := minimalHessian K hnu z0 A hA hreg
  let P := (scalarProjectionH K nu).toLinearMap
  let W := oneFormSector T P
  let iW : W →ₗ[ℝ] T.ker := Submodule.inclusion inf_le_left
  let eMer := originalNativeMeridionalDeRhamEquiv K A hA hAr hflat b P0 mu
  have hmer (w : W) : originalNativeMeridionalRestriction K A hA hAr hflat b P0 mu
      (L (iW w)) = 0 :=
    actual_realizes_has_zero_meridional_restriction K nu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeometry hframes hnu omega beta hbeta rA hrA hcollar
      (w : H K nu) (L (iW w)) (hL.1 (iW w)) rgeo hrgeo hrgeoTube sgeo eta
  let LM : W →ₗ[ℝ] originalNativeMeridionalDeRham K A hA hAr hflat b P0 mu :=
    { toFun := fun w => ⟨L (iW w), hmer w⟩
      map_add' := fun u v => Subtype.ext (by
        change L (iW (u + v)) = L (iW u) + L (iW v)
        exact (L.comp iW).map_add u v)
      map_smul' := fun (r : ℝ) (u : W) => Subtype.ext (by
        change L (iW (r • u)) = r • L (iW u)
        exact (L.comp iW).map_smul r u) }
  let F : W →ₗ[ℝ] meridionalH1Image rho mu := eMer.toLinearMap.comp LM
  have hzero (w : W) (hw : F w = 0) : w = 0 := by
    have hLM : LM w = 0 := by
      apply eMer.injective
      change F w =
        eMer (0 : originalNativeMeridionalDeRham K A hA hAr hflat b P0 mu)
      rw [eMer.map_zero]
      exact hw
    have hLw : L (iW w) = 0 := congrArg Subtype.val hLM
    have hreal : realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
        (w : H K nu) 0 := by
      have hcert := hL.1 (iW w)
      change realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
        (((iW w : T.ker) : H K nu)) (L (iW w)) at hcert
      change realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
        (((iW w : T.ker) : H K nu)) 0
      exact hLw ▸ hcert
    exact actual_oneForm_zero_of_zero_original_class K hnu z0 A hA hreg hflat b
      Rgeom S D Bframe hgeometry hframes omega beta hbeta rA hrA hcollar w hreal
  have hinj : Function.Injective F := by
    intro u v huv
    have hz : F (u - v) = 0 := by rw [map_sub, huv, sub_self]
    exact sub_eq_zero.mp (hzero (u - v) hz)
  have hsurj : Function.Surjective F := by
    intro c
    obtain ⟨B, Bn, hclosed, hBn, hphysical, hBclass⟩ := hcompact c
    obtain ⟨xi, h, hPh, hweak, hgraph⟩ := hharmonic Bn hclosed hBn
    let w : W := ⟨h, (partial_kernel_iff_zero_graph T h).mpr hgraph, hPh⟩
    let NB : NativeField K := fun p =>
      (0, toActual.symm.toContinuousLinearMap.comp (B.val p))
    have hNBpoint : ∀ p, kphi_scalar_native_oneform K (fun p => Bn p) p = NB p := by
      intro p
      apply Prod.ext
      · rfl
      · ext v
        apply toActual.injective
        exact (hphysical p v).trans (toActual.apply_symm_apply (B.val p v)).symm
    have hNB : NativeMemL2 K nu z0 NB :=
      nativeMemL2_of_native_ae K nu z0 _ NB hBn
        (Filter.Eventually.of_forall hNBpoint)
    have hAlpha : toH K nu z0 (kphi_scalar_native_oneform K (fun p => Bn p)) hBn =
        toH K nu z0 NB hNB :=
      (toH_eq_iff K hnu.ne' z0 _ NB hBn hNB).mpr
        (Filter.Eventually.of_forall hNBpoint)
    rcases hweak with ⟨f, a, hf, ha, hfXi, haDiff, hphysicalWeak⟩
    have hweakNative : kphi_actual_scalar_weak_gradient K hnu z0 A hA hAr
        (toH K nu z0 (nativeZeroForm K f) hf)
        (toH K nu z0 NB hNB -
          ((h : H K nu) - scalarProjectionH K nu h)) := by
      refine ⟨f, a, hf, ha, rfl, ?_, hphysicalWeak⟩
      simpa only [hPh, sub_zero, hAlpha] using haDiff
    have hSame : L (iW w) = (complementOriginalExactOneForms K A hA hAr).mkQ B :=
      _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstruction.actual_weak_exact_correction_preserves_original_class
        K hnu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry hframes L hL
        (iW w) B hNB f hf hweakNative
    refine ⟨w, ?_⟩
    have hLM : LM w = eMer.symm c := Subtype.ext (hSame.trans hBclass)
    change eMer (LM w) = c
    rw [hLM, eMer.apply_symm_apply]
  let eW : W ≃ₗ[ℝ] meridionalH1Image rho mu :=
    LinearEquiv.ofBijective F ⟨hinj, hsurj⟩
  obtain ⟨eS, hSvalue⟩ :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstruction.actual_scalar_H0_equivalence_basepoint
      K hnu z0 A hA hreg hflat b Rgeom S D Bframe hgeometry
  exact ⟨assembleDomainKernelEquiv T P (scalarProjectionH_idempotent K nu)
    (actual_scalarProjection_mem_kernel K hnu z0 A hA hreg hflat) eS eW⟩

/-- Literal fixed target only. This definition is NOT a proof of A-PHI. -/
private theorem actual_matrix2_product_topology_eq_norm_topology :
  (@Pi.topologicalSpace (Fin 2) (fun _ : Fin 2 => Fin 2 → ℂ)
    (fun _ : Fin 2 =>
      @Pi.topologicalSpace (Fin 2) (fun _ : Fin 2 => ℂ)
        (fun _ : Fin 2 => (inferInstance : TopologicalSpace ℂ))) :
    TopologicalSpace Matrix2) =
  (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace := by
  let up : UniformSpace Matrix2 :=
    @Pi.uniformSpace (Fin 2) (fun _ : Fin 2 => Fin 2 → ℂ)
      (fun _ : Fin 2 =>
        @Pi.uniformSpace (Fin 2) (fun _ : Fin 2 => ℂ)
          (fun _ : Fin 2 => (inferInstance : UniformSpace ℂ)))
  let un : UniformSpace Matrix2 :=
    (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace
  have hprod :
      (@Pi.topologicalSpace (Fin 2) (fun _ : Fin 2 => Fin 2 → ℂ)
        (fun _ : Fin 2 =>
          @Pi.topologicalSpace (Fin 2) (fun _ : Fin 2 => ℂ)
            (fun _ : Fin 2 => (inferInstance : TopologicalSpace ℂ))) :
        TopologicalSpace Matrix2) = up.toTopologicalSpace := by
    rfl
  have hu : up = un := by
    apply UniformSpace.ext
    rfl
  exact hprod.trans
    (congrArg (fun u : UniformSpace Matrix2 => u.toTopologicalSpace) hu)

private def originalPhiStatement : Prop :=
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)),
  SpatialClosureAt m hm nu hnu →
  ∀ z₀ : Circle,
    let K := targetRepresentative m
    let b := targetBasepoint m
    let mu := targetBasedMeridian m
    let rhoB := complementFlatHolonomy K (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
      (targetBaseline m hm).flat b
    Nonempty ((BaselineAt m hm nu hnu z₀).toFun.ker ≃ₗ[ℝ]
      (groupCohomology.H0 (adjointRep rhoB) × meridionalH1Image rhoB mu)) ∧
    ∀ lambda : birthTargetResidueInterval m,
      birthTargetLowerResidue m < lambda.val →
      let rhoF := complementFlatHolonomy K (targetFullResidueForm m hm lambda)
        (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda)
        (fun x => targetFullNativeForm_flat m hm
          (targetFullResidueParameter m hm lambda) x) b
      let rhoR := complementFlatHolonomy K (targetReferenceForm m hm lambda.val)
        (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetReferenceForm_contMDiff m hm lambda.val)
        (targetReferenceForm_flat m hm lambda.val) b
      Nonempty ((MinimalAt m hm nu hnu z₀ lambda).toFun.ker ≃ₗ[ℝ]
        (groupCohomology.H0 (adjointRep rhoF) × meridionalH1Image rhoF mu)) ∧
      Nonempty ((ReferenceAt m hm nu hnu z₀ lambda).toFun.ker ≃ₗ[ℝ]
        (groupCohomology.H0 (adjointRep rhoR) × meridionalH1Image rhoR mu))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- All ORIGINAL actual inputs are supplied here. The single internal path
identity argument is the bounded local lemma being implemented in this source;
it is not an extra premise of the reserved public originalPhi theorem. -/
private theorem originalPhi_of_path_dictionary
    (hPath : ∀ (K : Representative)
      (A : TangentMatrixForm (𝓡 3) (M := Complement K))
      (hA : ∀ x v, A x v ∈ su2)
      (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
      (hflat : ∀ x, complementCurvature K A x = 0) (b : Complement K)
      (p q : (x : Complement K) → Path.Homotopic.Quotient b x),
      complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p =
        complementOriginalDeRhamToGroupH1 K A hA hreg hflat b q) :
    originalPhiStatement := by
  classical
  have ht :
      (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) ℂ
        (inferInstance : TopologicalSpace ℂ)) =
      (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace := by
    delta instTopologicalSpaceMatrix instTopologicalSpaceMatrix._aux_1
    exact actual_matrix2_product_topology_eq_norm_topology
  unfold originalPhiStatement
  dsimp only
  intro m hm nu hnu hSpatial z0
  let K := targetRepresentative m
  let b := targetBasepoint m
  let P0 := actualComplementReferencePaths K b
  let q := targetReferencePaths m
  let mu := targetBasedMeridian m
  let D := targetBaseline m hm
  have hc :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalCompactL2Representatives.kphi_original_compact_L2_representatives
      m hm nu hnu z0
  have hh :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalHarmonicProjection.kphi_original_harmonic_projection
      m hm nu hnu hSpatial z0
  dsimp only at hc hh
  rcases hc with ⟨hcB, hcEnds⟩
  rcases hh with ⟨hhB, hhEnds⟩
  have hBreg : kphiNativeCanonicalRegularity K D.form := by
    simpa only [kphiNativeCanonicalRegularity, ht] using D.smooth
  have hBphi := actual_phi_of_compact_harmonic K hnu z0 D.form D.mem_su2 hBreg
    D.flat b (birthReferenceFrequency m) D.beta D.beta_smooth
    (BirthBaselineCoefficientBounds.radius K) (BirthBaselineCoefficientBounds.radius_pos K)
    (BirthBaselineCoefficientBounds.baseline_collar D)
    (collarBaseRadius K) (collarBaseRadius_pos K) (collarBaseRadius_lt_tube K) 1
    (collarRadialWhisker K b q)
    (compactPackage_change_paths K (nu : ℝ) z0 D.form D.mem_su2 D.smooth D.flat b
      P0 q mu (hPath K D.form D.mem_su2 D.smooth D.flat b P0 q) hcB) hhB
  refine ⟨?_, ?_⟩
  · simpa only [BaselineAt, targetBasedMeridian, K, b, D, q, mu] using hBphi
  · intro lambda hlo
    rcases hcEnds lambda hlo with ⟨hcF, hcR⟩
    rcases hhEnds lambda hlo with ⟨hhF, hhR⟩
    have hFreg : kphiNativeCanonicalRegularity K (targetFullResidueForm m hm lambda) := by
      simpa only [kphiNativeCanonicalRegularity, ht] using
        targetFullResidueForm_contMDiff m hm lambda
    have hFphi := actual_phi_of_compact_harmonic K hnu z0
      (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)
      hFreg (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x)
      b lambda.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda))
      (targetFullResidueBeta_contMDiff m hm lambda)
      (targetFullNativeRadius m hm) (targetFullNativeRadius_pos m hm)
      (targetFullResidueForm_collar m hm lambda)
      (collarBaseRadius K) (collarBaseRadius_pos K) (collarBaseRadius_lt_tube K) 1
      (collarRadialWhisker K b q)
      (compactPackage_change_paths K (nu : ℝ) z0
        (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda)
        (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x)
        b P0 q mu
        (hPath K (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)
          (targetFullResidueForm_contMDiff m hm lambda)
          (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x)
          b P0 q) hcF) hhF
    have hRreg : kphiNativeCanonicalRegularity K (targetReferenceForm m hm lambda.val) := by
      simpa only [kphiNativeCanonicalRegularity, ht] using
        targetReferenceForm_contMDiff m hm lambda.val
    have hRbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => targetReferenceBeta m hm lambda.val z.proj z.2) :=
      (targetReferenceBeta_joint_contMDiff m hm).comp
        (contMDiff_id.prodMk contMDiff_const)
    have hRcollar : NativeCollarNormalForm K (targetReferenceForm m hm lambda.val)
        lambda.val (targetReferenceBeta m hm lambda.val) (BirthBaselineCoefficientBounds.radius K) := by
      simpa only [targetReferenceForm, targetReferenceBeta,
        BirthBaselineCoefficientBounds.reference, BirthBaselineCoefficientBounds.referenceBeta]
        using BirthBaselineCoefficientBounds.reference_collar D lambda.val
    have hRphi := actual_phi_of_compact_harmonic K hnu z0
      (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val)
      hRreg (targetReferenceForm_flat m hm lambda.val) b lambda.val
      (targetReferenceBeta m hm lambda.val) hRbeta
      (BirthBaselineCoefficientBounds.radius K) (BirthBaselineCoefficientBounds.radius_pos K)
      hRcollar
      (collarBaseRadius K) (collarBaseRadius_pos K) (collarBaseRadius_lt_tube K) 1
      (collarRadialWhisker K b q)
      (compactPackage_change_paths K (nu : ℝ) z0
        (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetReferenceForm_contMDiff m hm lambda.val)
        (targetReferenceForm_flat m hm lambda.val) b P0 q mu
        (hPath K (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val)
          (targetReferenceForm_contMDiff m hm lambda.val)
          (targetReferenceForm_flat m hm lambda.val) b P0 q) hcR) hhR
    constructor
    · simpa only [MinimalAt, targetBasedMeridian, K, b, q, mu] using hFphi
    · simpa only [ReferenceAt, targetBasedMeridian, K, b, q, mu] using hRphi

/-- A-PHI. SAME actual domain-kernel, original H0 and literal meridional H1.
The based path-choice lemma is proved above; no provider premise remains. -/
theorem originalPhi :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)),
  SpatialClosureAt m hm nu hnu →
  ∀ z₀ : Circle,
    let K := targetRepresentative m
    let b := targetBasepoint m
    let mu := targetBasedMeridian m
    let rhoB := complementFlatHolonomy K (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
      (targetBaseline m hm).flat b
    Nonempty ((BaselineAt m hm nu hnu z₀).toFun.ker ≃ₗ[ℝ]
      (groupCohomology.H0 (adjointRep rhoB) × meridionalH1Image rhoB mu)) ∧
    ∀ lambda : birthTargetResidueInterval m,
      birthTargetLowerResidue m < lambda.val →
      let rhoF := complementFlatHolonomy K (targetFullResidueForm m hm lambda)
        (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda)
        (fun x => targetFullNativeForm_flat m hm
          (targetFullResidueParameter m hm lambda) x) b
      let rhoR := complementFlatHolonomy K (targetReferenceForm m hm lambda.val)
        (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetReferenceForm_contMDiff m hm lambda.val)
        (targetReferenceForm_flat m hm lambda.val) b
      Nonempty ((MinimalAt m hm nu hnu z₀ lambda).toFun.ker ≃ₗ[ℝ]
        (groupCohomology.H0 (adjointRep rhoF) × meridionalH1Image rhoF mu)) ∧
      Nonempty ((ReferenceAt m hm nu hnu z₀ lambda).toFun.ker ≃ₗ[ℝ]
        (groupCohomology.H0 (adjointRep rhoR) × meridionalH1Image rhoR mu)) := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  dsimp only
  exact originalPhi_of_path_dictionary originalDeRhamToGroupH1_pathChoice

/-- Finite-dimensionality is transported from both explicit target factors.
Rank zero alone is never used as a finite-dimensionality certificate. -/
private theorem fd_rank_of_product_equiv
    {V X Y : Type*}
    [AddCommGroup V] [Module ℝ V]
    [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (e : V ≃ₗ[ℝ] X × Y)
    (hX : FiniteDimensional ℝ X)
    (hY : FiniteDimensional ℝ Y)
    {n k : ℕ}
    (hn : Module.finrank ℝ X = n)
    (hk : Module.finrank ℝ Y = k) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V = n + k := by
  letI := hX
  letI := hY
  refine ⟨FiniteDimensional.of_injective e.toLinearMap e.injective, ?_⟩
  calc
    Module.finrank ℝ V = Module.finrank ℝ (X × Y) := e.finrank_eq
    _ = n + k := by rw [Module.finrank_prod, hn, hk]

/-- A bounded internal implication, not a replacement for the original theorem.
Its hPhi input must be supplied by the actual same-class construction below. -/
private theorem endpointKernelData_of_originalPhi
    (hPhi : originalPhiStatement) :
    ∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)),
      SpatialClosureAt m hm nu hnu → EndpointKernelDataAt m hm nu hnu := by
  intro m hm nu hnu hSpatial z0
  dsimp only [originalPhiStatement] at hPhi
  rcases hPhi m hm nu hnu hSpatial z0 with ⟨⟨eB⟩, hPhiEnds⟩
  let K := targetRepresentative m
  let b := targetBasepoint m
  let mu := targetBasedMeridian m
  let rhoB := complementFlatHolonomy K (targetBaseline m hm).form
    (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
    (targetBaseline m hm).flat b
  have hBC := target_baseline_native_restriction_consumer m hm
  have hBM : meridionalH1Image rhoB mu =
      LinearMap.ker (nativeCyclicRestriction rhoB mu) := by
    simpa only [rhoB, K, b, mu] using
      target_baseline_meridionalH1Image_eq_restrictionKernel m hm
  have hBHfd : FiniteDimensional ℝ (groupCohomology.H0 (adjointRep rhoB)) :=
    FiniteDimensional.of_finrank_pos (by
      rw [hBC.1]
      exact Nat.zero_lt_succ 0)
  have hBMfd : FiniteDimensional ℝ (meridionalH1Image rhoB mu) := by
    rw [hBM]
    exact hBC.2.1
  have hBMrank : Module.finrank ℝ (meridionalH1Image rhoB mu) = 2 := by
    rw [hBM]
    exact hBC.2.2
  have hB := fd_rank_of_product_equiv
    (V := ↥((BaselineAt m hm nu hnu z0).toFun.ker))
    eB hBHfd hBMfd hBC.1 hBMrank
  refine ⟨hB.1, by simpa using hB.2, ?_⟩
  intro lambda hlo
  rcases hPhiEnds lambda hlo with ⟨⟨eF⟩, ⟨eR⟩⟩
  let rhoF := complementFlatHolonomy K (targetFullResidueForm m hm lambda)
    (targetFullResidueForm_mem_su2 m hm lambda)
    (targetFullResidueForm_contMDiff m hm lambda)
    (fun x => targetFullNativeForm_flat m hm
      (targetFullResidueParameter m hm lambda) x) b
  let rhoR := complementFlatHolonomy K (targetReferenceForm m hm lambda.val)
    (targetReferenceForm_mem_su2 m hm lambda.val)
    (targetReferenceForm_contMDiff m hm lambda.val)
    (targetReferenceForm_flat m hm lambda.val) b
  have ht : targetFullResidueParameter m hm lambda =
      (⟨birthTargetParameter m hm lambda.val,
        KnotHolonomy.Handoff20261011.BirthMeridionalFullInterval.birthTargetParameter_mem_full m hm lambda.property⟩ :
        fullBirthParameterOpen m hm) := Subtype.ext rfl
  have hRhoF : rhoF = targetFullResidueRepresentation m hm lambda := by
    calc
      rhoF = targetFullRepresentation m hm
          (targetFullResidueParameter m hm lambda) := by
        simpa only [rhoF, K, b, targetFullResidueForm] using
          targetFullNativeForm_holonomy m hm (targetFullResidueParameter m hm lambda)
      _ = targetFullResidueRepresentation m hm lambda := by
        change targetFullRepresentation m hm (targetFullResidueParameter m hm lambda) =
          targetFullRepresentation m hm
            ⟨birthTargetParameter m hm lambda.val,
              KnotHolonomy.Handoff20261011.BirthMeridionalFullInterval.birthTargetParameter_mem_full m hm lambda.property⟩
        exact congrArg (targetFullRepresentation m hm) ht
  have hFC := target_full_residue_native_cohomology m hm lambda hlo
  rw [← hRhoF] at hFC
  rcases hFC with ⟨hFHfd, hFHrank, _, hFMfd, hFMrank, _⟩
  have hF := fd_rank_of_product_equiv
    (V := ↥((MinimalAt m hm nu hnu z0 lambda).toFun.ker))
    eF hFHfd hFMfd hFHrank hFMrank
  rcases target_reference_full_chamber_native_cohomology
      m hm lambda.val hlo lambda.property.2 with ⟨hRHrank, hRMbot, _⟩
  have hRHfd : FiniteDimensional ℝ (groupCohomology.H0 (adjointRep rhoR)) :=
    FiniteDimensional.of_finrank_pos (by
      rw [hRHrank]
      exact Nat.zero_lt_succ 0)
  have hRMfd : FiniteDimensional ℝ (meridionalH1Image rhoR mu) := by
    rw [hRMbot]
    infer_instance
  have hRMrank : Module.finrank ℝ (meridionalH1Image rhoR mu) = 0 := by
    rw [hRMbot]
    simp
  have hR := fd_rank_of_product_equiv
    (V := ↥((ReferenceAt m hm nu hnu z0 lambda).toFun.ker))
    eR hRHfd hRMfd hRHrank hRMrank
  exact ⟨hF.1, by simpa using hF.2, hR.1, by simpa using hR.2⟩

/-- A-KERNEL. The original all-three-branch finite kernel multiplicities. -/
theorem actual_endpointKernelData :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)), SpatialClosureAt m hm nu hnu → EndpointKernelDataAt m hm nu hnu := by
  letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
  letI : Module ℝ Matrix2 := boundaryMatrixModule
  letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  letI : LieRing Matrix2 := LieRing.ofAssociativeRing
  letI : Module ℝ su2 := nativeSU2Module
  letI := @coreFiber_topologicalAddGroup
  letI := @coreFiber_continuousSMul
  exact endpointKernelData_of_originalPhi originalPhi

end KnotHolonomy.ProofExecution20261021.Task0608KernelPhi

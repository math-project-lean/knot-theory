import KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryLocalPrimitive
import KnotHolonomy.ContractRevision20261031.ActualAbelianRootCoefficient

/-!
Carry the same local scalar primitive from its actual native chart to
the ORIGINAL oriented global complement coordinates used by the weak
curl tests. Only genuine chart/diffeomorphism chain rules are used.
The derivative is the already defined literal physical root coefficient.
The patch and primitive precede eta; no global potential is asserted.
SOURCE_ONLY until matching native and recursive-axiom receipts pass.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryCoordinatePrimitive
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2Coordinates SU2HilbertTrace
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualAbelianBoundaryLocalPrimitive ActualAbelianBoundaryScalarConnection
open ActualAbelianRootCoefficient ActualAbelianRootReadouts ActualClosedScalarModelWeak

private theorem complementChartForm_source_apply (L : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement L))
    (a p : Complement L) (hp : p ∈ (extChartAt (𝓡 3) a).source)
    (v : TangentSpace (𝓡 3) p) :
    complementChartForm L A a (extChartAt (𝓡 3) a p) (chartVelocity L a p v) = A p v := by
  have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 3) hp
  rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ] at hi
  have hv := congrArg (fun D => D v) hi
  simp only [complementChartForm,coordinatePullback,ContinuousLinearMap.comp_apply,
    chartVelocity,mvfderiv]
  change A ((extChartAt (𝓡 3) a).symm (extChartAt (𝓡 3) a p))
    (mfderiv 𝓘(ℝ,ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm
      (extChartAt (𝓡 3) a p)
      (mfderiv (𝓡 3) 𝓘(ℝ,ComplementCoordinates) (extChartAt (𝓡 3) a) p v)) = A p v
  rw [show mfderiv 𝓘(ℝ,ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm
      (extChartAt (𝓡 3) a p)
      (mfderiv (𝓡 3) 𝓘(ℝ,ComplementCoordinates) (extChartAt (𝓡 3) a) p v) = v from hv]
  exact congrArg (fun q : Complement L => A q (show TangentSpace (𝓡 3) q from v))
    ((extChartAt (𝓡 3) a).left_inv hp)

private theorem coordinateExtension_contDiffAt (L : Representative) (anchor : Circle)
    (f : Complement L → ℝ) (p : Complement L)
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ f p) :
    ContDiffAt ℝ ∞ (complementCoordinateExtension L anchor f) (complementCoordinates L anchor p) := by
  let e := complementCoordinateDiffeomorph L anchor
  let x : complementCoordinateOpen L anchor := e p
  have hf' : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ f (e.symm x) := by
    simpa only [x,e,Diffeomorph.symm_apply_apply] using hf
  have h := hf'.comp x e.symm.contMDiffAt
  have he : (fun y : complementCoordinateOpen L anchor =>
      complementCoordinateExtension L anchor f y) = f ∘ e.symm := by
    funext y
    exact Subtype.val_injective.extend_apply _ _ y
  rw [← he] at h
  exact ((contMDiffAt_subtype_iff (x := x)).mp h).contDiffAt

private theorem coordinateExtension_derivative (L : Representative) (anchor : Circle)
    (f : Complement L → ℝ) (p : Complement L)
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ f p) (v : R3) :
    fderiv ℝ (complementCoordinateExtension L anchor f) (complementCoordinates L anchor p) v =
      mvfderiv (𝓡 3) f p (complementCoordinateFrame L anchor p v) := by
  let g := complementCoordinateExtension L anchor f
  have hg := ((coordinateExtension_contDiffAt L anchor f p hf).differentiableAt (by simp)).mdifferentiableAt
  have hc := (complementCoordinates_contMDiff L anchor).mdifferentiable (by simp) p
  have he : g ∘ complementCoordinates L anchor = f :=
    funext (fun q => complementCoordinateExtension_apply L anchor f q)
  have hd := mvfderiv_comp p hg hc
  rw [he,mvfderiv_eq_fderiv] at hd
  have hh := congrArg (fun D => D (complementCoordinateFrame L anchor p v)) hd
  change mvfderiv (𝓡 3) f p (complementCoordinateFrame L anchor p v) =
    fderiv ℝ g (complementCoordinates L anchor p)
      (mvfderiv (𝓡 3) (complementCoordinates L anchor) p
        (complementCoordinateFrame L anchor p v)) at hh
  rw [complementCoordinateFrame_velocity] at hh
  exact hh.symm

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

/-- A genuine native local primitive of the original boundary connection,
obtained from the radial primitive in its unchanged native chart. -/
theorem exists_actualBoundaryNativeScalarPrimitive
    (hAb : AbelianBoundary S) (side : Bool)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) :
    ∃ W : Set (Complement (ASDGeometry.endKnot (K := K) side)), IsOpen W ∧ a ∈ W ∧
      ∃ f : Complement (ASDGeometry.endKnot (K := K) side) → ℝ,
        f a = 0 ∧ (∀ p ∈ W, ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ f p) ∧
        ∀ p ∈ W, ∀ v : TangentSpace (𝓡 3) p,
          (S.boundary side).val p v = mvfderiv (𝓡 3) f p v • H := by
  run_tac Lean.logInfo "nativePrimitive.stage0"
  let L := ASDGeometry.endKnot (K := K) side
  let za := extChartAt (𝓡 3) a a
  have hdata := exists_actualBoundaryChartScalarPrimitive S hAb side a za
    (mem_extChartAt_target a)
  run_tac Lean.logInfo "nativePrimitive.stage1"
  let R : ℝ := Classical.choose hdata
  have hRdata := Classical.choose_spec hdata
  have hR : 0 < R := hRdata.1
  let psi : ComplementCoordinates → ℝ := Classical.choose hRdata.2.2
  have hpdata := Classical.choose_spec hRdata.2.2
  have hpsi0 : psi za = 0 := hpdata.1
  have hpsi : ContDiffOn ℝ ∞ psi (Metric.ball za R) := hpdata.2.1
  have hd : ∀ z ∈ Metric.ball za R,
      HasFDerivAt psi (actualBoundaryChartScalarConnection S side a z) z := hpdata.2.2.1
  have hrec := hpdata.2.2.2
  run_tac Lean.logInfo "nativePrimitive.stage2"
  let W : Set (Complement L) := (extChartAt (𝓡 3) a).source ∩
    (extChartAt (𝓡 3) a) ⁻¹' Metric.ball za R
  have hchart (p : Complement L) (hp : p ∈ (extChartAt (𝓡 3) a).source) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ,ComplementCoordinates) ∞ (extChartAt (𝓡 3) a) p :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr (fun p hp =>
    inter_mem ((isOpen_extChartAt_source a).mem_nhds hp.1)
      ((hchart p hp.1).continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hp.2)))
  run_tac Lean.logInfo "nativePrimitive.stage3"
  have haW : a ∈ W := by
    change a ∈ (extChartAt (𝓡 3) a).source ∧ za ∈ Metric.ball za R
    exact ⟨mem_extChartAt_source a,Metric.mem_ball_self hR⟩
  run_tac Lean.logInfo "nativePrimitive.stage3a"
  let f : Complement L → ℝ := psi ∘ extChartAt (𝓡 3) a
  run_tac Lean.logInfo "nativePrimitive.stage3b"
  have hf (p : Complement L) (hp : p ∈ W) : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ f p := by
    have hpsiP : ContDiffAt ℝ ∞ psi (extChartAt (𝓡 3) a p) :=
      hpsi.contDiffAt (Metric.isOpen_ball.mem_nhds hp.2)
    have hchartP : ContMDiffAt (𝓡 3) 𝓘(ℝ,ComplementCoordinates) ∞
        (extChartAt (𝓡 3) a) p := hchart p hp.1
    exact ContDiffAt.comp_contMDiffAt (I := 𝓡 3) (g := psi)
      (f := fun q : Complement L => extChartAt (𝓡 3) a q) hpsiP hchartP
  run_tac Lean.logInfo "nativePrimitive.stage4"
  refine ⟨W,hW,haW,f,hpsi0,hf,?_⟩
  intro p hp v
  have hpv := congrArg (fun D => D v) (mvfderiv_comp p
    ((hd _ hp.2).differentiableAt.mdifferentiableAt) ((hchart p hp.1).mdifferentiableAt (by simp)))
  rw [mvfderiv_eq_fderiv] at hpv
  change mvfderiv (𝓡 3) f p v =
    fderiv ℝ psi (extChartAt (𝓡 3) a p) (chartVelocity L a p v) at hpv
  run_tac Lean.logInfo "nativePrimitive.stage5"
  calc
    (S.boundary side).val p v = complementChartForm L (S.boundary side).val a
        (extChartAt (𝓡 3) a p) (chartVelocity L a p v) :=
      (complementChartForm_source_apply L (S.boundary side).val a p hp.1 v).symm
    _ = fderiv ℝ psi (extChartAt (𝓡 3) a p) (chartVelocity L a p v) • H :=
      hrec _ hp.2 _
    _ = mvfderiv (𝓡 3) f p v • H := congrArg (fun r : ℝ => r • H) hpv.symm

/-- The local primitive uses exactly the coefficient appearing in the
original global-coordinate weak equation. Its choice precedes every eta.
No source/target chart or orientation is replaced. -/
theorem exists_actualBoundaryCoordinateScalarPrimitive
    (hAb : AbelianBoundary S) (side : Bool) (anchor : Circle)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) :
    ∃ V : Set (Model 3), IsOpen V ∧
      SphereChart.euclideanCoordinates (complementCoordinates
        (ASDGeometry.endKnot (K := K) side) anchor a) ∈ V ∧
      V ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) anchor ∧
      ∃ psi : Model 3 → ℝ, ContDiffOn ℝ ∞ psi V ∧
        psi (SphereChart.euclideanCoordinates (complementCoordinates
          (ASDGeometry.endKnot (K := K) side) anchor a)) = 0 ∧
        ∀ x ∈ V, ∀ i : Fin 3,
          fderiv ℝ psi x (EuclideanSpace.basisFun (Fin 3) ℝ i) =
            scalarModelConnectionCoefficient (ASDGeometry.endKnot (K := K) side) anchor
              (S.boundary side).val (S.boundary side).property.1 i x := by
  let L := ASDGeometry.endKnot (K := K) side
  obtain ⟨W,hW,haW,f,hfa,hf,hdf⟩ := exists_actualBoundaryNativeScalarPrimitive S hAb side a
  let g := complementCoordinateExtension L anchor f
  let M : Complement L → Model 3 := fun p =>
    SphereChart.euclideanCoordinates (complementCoordinates L anchor p)
  let V := M '' W
  let psi : Model 3 → ℝ := g ∘ SphereChart.euclideanCoordinates.symm
  have hcoord : IsOpenMap (complementCoordinates L anchor) :=
    (complementCoordinateOpen L anchor).isOpen.isOpenMap_subtype_val.comp
      (complementCoordinateDiffeomorph L anchor).toHomeomorph.isOpenMap
  have hV : IsOpen V :=
    (SphereChart.euclideanCoordinates.toHomeomorph.isOpenMap.comp hcoord) W hW
  have hg (p : Complement L) (hp : p ∈ W) : ContDiffAt ℝ ∞ g (complementCoordinates L anchor p) :=
    coordinateExtension_contDiffAt L anchor f p (hf p hp)
  have hpsi (p : Complement L) (hp : p ∈ W) : ContDiffAt ℝ ∞ psi (M p) := by
    have hh := (hg p hp).comp (M p) SphereChart.euclideanCoordinates.symm.contDiff.contDiffAt
    simpa only [M,ContinuousLinearEquiv.symm_apply_apply] using hh
  refine ⟨V,hV,⟨a,haW,rfl⟩,?_,psi,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    change SphereChart.euclideanCoordinates.symm
      (SphereChart.euclideanCoordinates (complementCoordinates L anchor p)) ∈ complementCoordinateOpen L anchor
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact complementCoordinates_mem L anchor p
  · rintro _ ⟨p,hp,rfl⟩
    exact (hpsi p hp).contDiffWithinAt
  · change complementCoordinateExtension L anchor f
      (SphereChart.euclideanCoordinates.symm
        (SphereChart.euclideanCoordinates (complementCoordinates L anchor a))) = 0
    rw [ContinuousLinearEquiv.symm_apply_apply,complementCoordinateExtension_apply]
    exact hfa
  · rintro _ ⟨p,hp,rfl⟩ i
    have hder : fderiv ℝ psi (M p) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
        mvfderiv (𝓡 3) f p (complementCoordinateFrame L anchor p (Pi.single i 1)) := by
      rw [show psi = g ∘ SphereChart.euclideanCoordinates.symm from rfl,
        fderiv_comp _ (by simpa only [M,ContinuousLinearEquiv.symm_apply_apply] using
          (hg p hp).differentiableAt (by simp))
          SphereChart.euclideanCoordinates.symm.differentiableAt,
        SphereChart.euclideanCoordinates.symm.fderiv]
      change fderiv ℝ g (SphereChart.euclideanCoordinates.symm (M p))
        (SphereChart.euclideanCoordinates.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)) = _
      rw [show M p = SphereChart.euclideanCoordinates (complementCoordinates L anchor p) from rfl,
        ContinuousLinearEquiv.symm_apply_apply,← euclideanCoordinates_coordinate_direction i,
        ContinuousLinearEquiv.symm_apply_apply]
      exact coordinateExtension_derivative L anchor f p (hf p hp) (Pi.single i 1)
    have ha : tangentFormToSU2 (𝓡 3) (S.boundary side).val (S.boundary side).property.1 p
        (complementCoordinateFrame L anchor p (Pi.single i 1)) =
        diagonalInjection (mvfderiv (𝓡 3) f p (complementCoordinateFrame L anchor p (Pi.single i 1))) := by
      apply Subtype.val_injective
      simpa only [tangentFormToSU2_coe,diagonalInjection_coe] using hdf p hp
        (complementCoordinateFrame L anchor p (Pi.single i 1))
    rw [hder]
    change mvfderiv (𝓡 3) f p (complementCoordinateFrame L anchor p (Pi.single i 1)) =
      complementCoordinateExtension L anchor (fun q => SU2Coordinates.diagonalProjection
        (tangentFormToSU2 (𝓡 3) (S.boundary side).val (S.boundary side).property.1 q
          (complementCoordinateFrame L anchor q (Pi.single i 1))))
        (SphereChart.euclideanCoordinates.symm (M p))
    rw [show M p = SphereChart.euclideanCoordinates (complementCoordinates L anchor p) from rfl,
      ContinuousLinearEquiv.symm_apply_apply,complementCoordinateExtension_apply,
      ha,physical_diagonal_projection]

#print axioms complementChartForm_source_apply
#print axioms coordinateExtension_contDiffAt
#print axioms coordinateExtension_derivative
#print axioms exists_actualBoundaryNativeScalarPrimitive
#print axioms exists_actualBoundaryCoordinateScalarPrimitive
end KnotHolonomy.ContractRevision20261031.ActualBoundaryCoordinatePrimitive
end

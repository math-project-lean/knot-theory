import KnotHolonomy.ContractRevision20261031.ActualBoundaryKernelLocalContinuous
import KnotHolonomy.ContractRevision20261031.ActualBoundaryModelWeakCurl
import KnotHolonomy.ContractRevision20261031.NativeLocalConeCoordinateReadout

/-!
Continuous AE representatives of the SAME physical one-form's ordinary
coordinate readouts. The actual kernel supplies the local C0 boundary
field; original coframe continuity and the proved physical density supply
the readout and AE change of variables. The open patch is selected before
eta, and no values of the rough original representative on curves are used.
SOURCE_ONLY until exact native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryModelContinuousReadouts
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ActualBoundaryKernelBalance ActualBoundaryOneFormWeakClosed
open ActualBoundaryCoordinateWeakCurl ActualBoundaryModelWeakCurl ActualClosedScalarModelWeak
open ActualBoundaryKernelLocalContinuous NativeLocalConeCoordinateReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

theorem exists_actualBoundaryModelOneForm_continuous
    (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    ∃ V : Set (Model 3), IsOpen V ∧
      nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p ∈ V ∧
      V ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0 ∧
      ∀ eta : actualBoundaryOneFormKernel S hS z0 side,
        ∃ a : Fin 3 → HilbertSU2 → Model 3 → ℝ,
          (∀ i X, ContinuousOn (a i X) V) ∧
          ∀ i X, actualBoundaryModelOneFormReadout S hS z0 side eta i X =ᵐ[volume.restrict V] a i X := by
  let L := ASDGeometry.endKnot (K := K) side
  obtain ⟨U,hU,hpU,hkernel⟩ := exists_actualBoundaryKernel_local_continuous S hS z0 side p
  let V := nativeConeModelCoordinates L z0 '' U
  have hV : IsOpen V := (nativeConeModelCoordinates_isOpenEmbedding L z0).isOpenMap U hU
  refine ⟨V,hV,⟨p,hpU,rfl⟩,?_,?_⟩
  · rintro x ⟨q,hq,rfl⟩
    change SphereChart.euclideanCoordinates.symm
      (SphereChart.euclideanCoordinates (complementCoordinates L z0 q)) ∈ complementCoordinateOpen L z0
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact complementCoordinates_mem L z0 q
  · intro eta
    obtain ⟨g,hg,hga⟩ := hkernel eta.val.val eta.val.property
    let f (i : Fin 3) (X : HilbertSU2) (q : Complement L) : ℝ :=
      inner ℝ ((fiberReconstruct L (nu : ℝ) z0 q (g q)).2
        (complementCoordinateFrame L z0 q (Pi.single i 1))) X
    let a (i : Fin 3) (X : HilbertSU2) : Model 3 → ℝ := nativeConeModelScalarReadout L z0 (f i X)
    have hnu : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.metric.1.ne'
    refine ⟨a,?_,?_⟩
    · intro i X
      exact nativeConeModelScalarReadout_continuousOn L z0 U hU (f i X)
        (nativeContinuousCoframeReadout L hnu z0 U g hg (Pi.single i 1) X)
    · intro i X
      let f0 : Complement L → ℝ := fun q => inner ℝ
        (actualBoundaryOneFormValue S hS z0 side eta q
          (complementCoordinateFrame L z0 q (Pi.single i 1))) X
      have he : f0 =ᵐ[(patchedConeMeasure L (nu : ℝ)).restrict U] f i X := by
        filter_upwards [hga] with q hq
        change inner ℝ ((fiberReconstruct L (nu : ℝ) z0 q (eta.val.val q)).2
          (complementCoordinateFrame L z0 q (Pi.single i 1))) X = _
        rw [hq]
      exact nativeConeModelScalarReadout_ae L hnu z0 U hU f0 (f i X) he

#print axioms exists_actualBoundaryModelOneForm_continuous
end KnotHolonomy.ContractRevision20261031.ActualBoundaryModelContinuousReadouts
end

import KnotHolonomy.ContractRevision20261021.ActualEndLocalIsometry
import KnotHolonomy.ContractRevision20261021.ScalarJetNormNaturality

/-!
UNVERIFIED DRAFT. For every original regular weight, every normalized actual
scalar jet is invariant under the genuine outward end translation. The input
is the original geometry and exact end-value formula. The conclusion is a
calculated all-order statement, not a newly assumed derivative bound.

Together with actual ordinary/full-normal bounds on a compact initial slab,
this is the tail supplier for global finite-order multiplier estimates.
Compactness of the deleted-axis complement is never asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.RegularWeightEndTranslation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeEndPhysicalInverse NativeEndTranslationGeometry NativeEndTranslation
open ScalarNativeJets ScalarJetNormNaturality ActualEndLocalIsometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement G → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    E atlas reducible delta phi)

include hphi in
/-- The exact value multiplier comes from the original t>1 branch
formula at the two actual physical points. -/
theorem actualRegularWeight_endShift
    (side : Bool) (c : ℝ) (hc : 0 ≤ c) (p : endSource (G := G) side)
    (ht : 1 < p.val.2.val) :
    phi (nativeEndPhysicalMap G side c hc p) =
      Real.exp (actualEndLogRate reducible delta side * c) *
        phi (endSourcePoint (G := G) side p) := by
  classical
  have htt : 1 < (nativeEndShift c hc p.val).2.val := by
    change 1 < p.val.2.val + c
    linarith
  have h0 := hphi.1.2.2.2 side p.val ht p.property
  have h1 := hphi.1.2.2.2 side (nativeEndShift c hc p.val) htt
    ((nativeEndShift_offAxis_iff G side c hc p.val).mpr p.property)
  change phi (ASDGeometry.endPoint G side (nativeEndShift c hc p.val) _) =
    Real.exp (actualEndLogRate reducible delta side * c) *
      phi (ASDGeometry.endPoint G side p.val p.property)
  rw [h0,h1]
  by_cases hr : reducible side
  · simp only [hr,if_pos,actualEndLogRate,nativeEndShift,nativePositiveTimeShift]
    rw [← Real.exp_add]
    congr 1
    ring
  · simp [hr,actualEndLogRate]

include hphi in
/-- The same value formula expressed on the original physical tail. -/
theorem actualRegularWeight_physicalTranslation
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement G) (hq : q ∈ actualPhysicalEndTail G side) :
    phi (nativePhysicalEndTranslation G side anchor c hc q) =
      Real.exp (actualEndLogRate reducible delta side * c) * phi q := by
  let par := (nativeEndBaseChart G side anchor).symm q
  have hp : 1 < par.val.2.val := by
    change 1 < ((nativeEndBaseChart G side anchor).symm q).val.2.val
    rw [nativeEndBaseChart_symm_eq_parameter G side anchor q hq.1]
    change 1 < (endParameter G side (nativeEndPhysicalAnchor G side anchor) q).2.val
    rw [endParameter_time G side (nativeEndPhysicalAnchor G side anchor) q hq.1]
    exact hq.2
  have hpoint : endSourcePoint (G := G) side par = q :=
    (nativeEndBaseChart G side anchor).right_inv
      ((nativeEndBaseChart_target_iff G side anchor q).mpr hq.1)
  rw [nativePhysicalEndTranslation_apply]
  exact (actualRegularWeight_endShift E atlas hphi side c hc par hp).trans
    (congrArg (fun x => Real.exp (actualEndLogRate reducible delta side * c) * phi x) hpoint)

variable (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)

include hD in
/-- Every finite scalar jet scales by the same positive constant as the
original scalar itself. The genuine local metric isometry supplies all
Levi-Civita corrections through scalarJetNorm_pullback. -/
theorem actualRegularWeight_scalarJetNorm_physicalTranslation
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (j : ℕ) (q : ASDGeometry.Complement G) (hq : q ∈ actualPhysicalEndTail G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    scalarJetNorm D.metric phi hphi.1.1 j
      (nativePhysicalEndTranslation G side anchor c hc q) =
      Real.exp (actualEndLogRate reducible delta side * c) *
        scalarJetNorm D.metric phi hphi.1.1 j q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let a := Real.exp (actualEndLogRate reducible delta side * c)
  have hn := scalarJetNorm_pullback D.metric D.metric
    (nativePhysicalEndTranslation G side anchor c hc) (actualPhysicalEndTail G side)
    (actualPhysicalEndTail_isOpen G side)
    (actualPhysicalEndTranslation_tail_contMDiffOn G side anchor c hc)
    (fun x hx => actualPhysicalEndTranslation_isInvertible G nu D hD side anchor c hc x hx)
    (fun x hx => actualPhysicalEndTranslation_metric G nu D hD side anchor c hc x hx)
    (fun x => a*phi x) phi (contMDiff_const.mul hphi.1.1) hphi.1.1
    (fun x hx => (actualRegularWeight_physicalTranslation E atlas hphi
      side anchor c hc x hx).symm) j q hq
  rw [scalarJetNorm_const_mul,abs_of_pos (Real.exp_pos _)] at hn
  exact hn.symm

include hD in
/-- The normalized derivatives needed by physical conjugation have no
growth along the exact original tail, in every finite order. -/
theorem actualRegularWeight_normalizedScalarJetNorm_physicalTranslation
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (j : ℕ) (q : ASDGeometry.Complement G) (hq : q ∈ actualPhysicalEndTail G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (phi (nativePhysicalEndTranslation G side anchor c hc q))⁻¹ *
        scalarJetNorm D.metric phi hphi.1.1 j
          (nativePhysicalEndTranslation G side anchor c hc q) =
      (phi q)⁻¹ * scalarJetNorm D.metric phi hphi.1.1 j q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [actualRegularWeight_physicalTranslation E atlas hphi side anchor c hc q hq,
    actualRegularWeight_scalarJetNorm_physicalTranslation E atlas hphi D hD
      side anchor c hc j q hq]
  have ha : Real.exp (actualEndLogRate reducible delta side * c) ≠ 0 :=
    (Real.exp_pos _).ne'
  have hp : phi q ≠ 0 := (hphi.1.2.1 q).1.ne'
  field_simp

#print axioms actualRegularWeight_endShift
#print axioms actualRegularWeight_physicalTranslation
#print axioms actualRegularWeight_scalarJetNorm_physicalTranslation
#print axioms actualRegularWeight_normalizedScalarJetNorm_physicalTranslation

end KnotHolonomy.ContractRevision20261021.RegularWeightEndTranslation

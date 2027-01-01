import CT01ActualChartBallSupport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOrientationSection
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001 SourceOpenCollarGluing GP031045V2 GP031050
attribute [local instance] quotientTopology
open CT01ActualChartBallSupport
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G
local notation "H(" p ")" => integralRelativeHomology 2 (({p} : Set Y)ᶜ)

private theorem absolute_support_factors (K L : Set Y) (h : L ⊆ K)
    (u : integralSingularHomology 2 Y) :
    supportRestrict 2 h (integralAbsoluteToRelative 2 Kᶜ u) =
      integralAbsoluteToRelative 2 Lᶜ u := by
  let hf : MapsTo (ContinuousMap.id Y) Kᶜ Lᶜ := fun _ ha hb => ha (h hb)
  have hh := DFunLike.congr_fun (integralAbsoluteToRelative_natural 2 (ContinuousMap.id Y) hf) u
  simpa [supportRestrict, hf, integralSingularHomologyMap_id] using hh.symm

/-- A local section of the actual integral orientation system, expressed using
one underlying supported class on a closed ball in each actual chart. No
smooth ray is supplied by this definition. -/
def ActualOrientationSectionLocallySupported (s : ∀ p : Y, H(p)) : Prop :=
  ∀ p : Y, ∃ (e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
    closedBall c r ⊆ e.target ∧
    ∃ (W : Set Y), IsOpen W ∧ p ∈ W ∧
    ∃ (incl : W ⊆ e.symm '' closedBall c r)
      (a : integralRelativeHomology 2 (e.symm '' closedBall c r)ᶜ),
      ∀ (q : Y) (hq : q ∈ W),
        supportRestrict 2 (singleton_subset_iff.mpr (incl hq)) a = s q

/-- Agreement of an absolute cycle with the original pointwise orientation
is clopen once *that same family* is supported on actual chart balls. -/
theorem actual_orientation_agreement_isClopen (u : integralSingularHomology 2 Y)
    (s : ∀ p : Y, H(p)) (localS : ActualOrientationSectionLocallySupported x d G s) :
    IsClopen {p : Y | integralAbsoluteToRelative 2 ({p}:Set Y)ᶜ u = s p} := by
  let A := {p : Y | integralAbsoluteToRelative 2 ({p}:Set Y)ᶜ u = s p}
  have LC (p : Y) : ∃ W : Set Y, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, p ∈ A ↔ q ∈ A := by
    obtain ⟨e,c,r,inside,W,op,pW,incl,a,read⟩ := localS p
    let K := e.symm '' closedBall c r
    have agree (q : Y) (hq : q ∈ W) :
        q ∈ A ↔ integralAbsoluteToRelative 2 Kᶜ u = a := by
      let h : ({q}:Set Y) ⊆ K := singleton_subset_iff.mpr (incl hq)
      change integralAbsoluteToRelative 2 ({q}:Set Y)ᶜ u = s q ↔ _
      rw [← absolute_support_factors x d G K ({q}:Set Y) h u,← read q hq]
      exact (actualClosedBallSupportPoint_bijective x d G 2 e c r inside q (incl hq)).injective.eq_iff
    exact ⟨W,op,pW,fun q hq => (agree p pW).trans (agree q hq).symm⟩
  change IsClopen A
  have opa : IsOpen A := isOpen_iff_mem_nhds.mpr (fun p hp => by
    obtain ⟨W,oW,pW,rW⟩ := LC p
    exact Filter.mem_of_superset (oW.mem_nhds pW) (fun q hq => (rW q hq).mp hp))
  have opac : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr (fun p hp => by
    obtain ⟨W,oW,pW,rW⟩ := LC p
    exact Filter.mem_of_superset (oW.mem_nhds pW) (fun q hq h => hp ((rW q hq).mpr h)))
  exact ⟨isOpen_compl_iff.mp opac,opa⟩

theorem actual_orientation_agreement_everywhere [PreconnectedSpace Y]
    (u : integralSingularHomology 2 Y)
    (s : ∀ p : Y, H(p)) (localS : ActualOrientationSectionLocallySupported x d G s)
    (q : Y) (hq : integralAbsoluteToRelative 2 ({q}:Set Y)ᶜ u = s q) (p : Y) :
    integralAbsoluteToRelative 2 ({p}:Set Y)ᶜ u = s p := by
  let A := {p : Y | integralAbsoluteToRelative 2 ({p}:Set Y)ᶜ u = s p}
  have same : A = univ := (actual_orientation_agreement_isClopen x d G u s localS).eq_univ ⟨q,hq⟩
  exact (same.symm ▸ mem_univ p : p ∈ A)

#print axioms actual_orientation_agreement_isClopen
#print axioms actual_orientation_agreement_everywhere
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOrientationSection

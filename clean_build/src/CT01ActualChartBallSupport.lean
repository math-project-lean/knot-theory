import CT01ActualOutgoingPostedFrame
import CT01ActualOutgoingPointMap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualChartBallSupport
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001 SourceOpenCollarGluing GP031045V2 GP031050
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G

/-- The literal support restriction, induced by the identity on the absolute space. -/
def supportRestrict (n : ℕ) {X : Type} [TopologicalSpace X] {K L : Set X} (h : L ⊆ K) :=
  integralRelativeHomologyMap n (ContinuousMap.id X)
    (show MapsTo (ContinuousMap.id X) Kᶜ Lᶜ from fun _ ha hb => ha (h hb))

/-- Compact chart support, including closed balls with more than one point, uses genuine integral excision. -/
def actualCompactChartExcision (n : ℕ) (U K : Set Y) (hU : IsOpen U) (hK : IsCompact K)
    (inside : K ⊆ U) :
    integralRelativeHomology n ((Subtype.val : U → Y) ⁻¹' Kᶜ) ≅ integralRelativeHomology n Kᶜ := by
  have hclosed : IsClosed K := by
    let _ : T2Space Y := GP031054.originalSigmaHausdorff x d G
    exact hK.isClosed
  have hc : Kᶜ ∪ U = univ := by
    apply eq_univ_of_forall
    intro q
    by_cases hq : q ∈ K
    · exact Or.inr (inside hq)
    · exact Or.inl hq
  exact integralRelativeOpenExcisionIso n Kᶜ U hclosed.isOpen_compl hU hc

/-- Under the *same* actual chart excision, restriction from compact support to a smaller
compact support is conjugate to the restriction within the chart. -/
theorem actualCompactChartExcision_natural (n : ℕ) (U K L : Set Y) (hU : IsOpen U)
    (hK : IsCompact K) (hL : IsCompact L) (inside : K ⊆ U) (h : L ⊆ K) :
    (supportRestrict n h) ∘ₗ (actualCompactChartExcision x d G n U K hU hK inside).hom.hom =
      (actualCompactChartExcision x d G n U L hU hL (h.trans inside)).hom.hom ∘ₗ
        supportRestrict n (preimage_mono h : (Subtype.val : U → Y) ⁻¹' L ⊆
          (Subtype.val : U → Y) ⁻¹' K) := by
  let i : C(U,Y) := singularSubspaceInclusion U
  have eK : (actualCompactChartExcision x d G n U K hU hK inside).hom.hom =
      integralRelativeHomologyMap n i (fun _ hp => hp) := by
    unfold actualCompactChartExcision
    apply integralRelativeOpenExcisionIso_hom
  have eL : (actualCompactChartExcision x d G n U L hU hL (h.trans inside)).hom.hom =
      integralRelativeHomologyMap n i (fun _ hp => hp) := by
    unfold actualCompactChartExcision
    apply integralRelativeOpenExcisionIso_hom
  rw [eK,eL]
  unfold supportRestrict
  rw [←integralRelativeHomologyMap_comp,←integralRelativeHomologyMap_comp]
  rfl

/-- Exact transport of the local model's restriction isomorphism to actual OriginalSigma.
In the intended application K is the same closed chart ball and L is an arbitrary interior point. -/
theorem actualCompactChartSupport_restrict_bijective (n : ℕ) (U K L : Set Y) (hU : IsOpen U)
    (hK : IsCompact K) (hL : IsCompact L) (inside : K ⊆ U) (h : L ⊆ K)
    (chart : Function.Bijective (supportRestrict n
      (preimage_mono h : (Subtype.val : U → Y) ⁻¹' L ⊆ (Subtype.val : U → Y) ⁻¹' K))) :
    Function.Bijective (supportRestrict n h) := by
  let eK := (actualCompactChartExcision x d G n U K hU hK inside).toLinearEquiv
  let eL := (actualCompactChartExcision x d G n U L hU hL (h.trans inside)).toLinearEquiv
  let R := supportRestrict n (preimage_mono h : (Subtype.val : U → Y) ⁻¹' L ⊆
    (Subtype.val : U → Y) ⁻¹' K)
  have compat (a : _) : supportRestrict n h (eK a) = eL (R a) :=
    DFunLike.congr_fun (actualCompactChartExcision_natural x d G n U K L hU hK hL inside h) a
  constructor
  · intro a b hab
    obtain ⟨aa,rfl⟩ := eK.surjective a
    obtain ⟨bb,rfl⟩ := eK.surjective b
    exact congrArg eK (chart.1 (eL.injective ((compat aa).symm.trans (hab.trans (compat bb)))))
  · intro b
    obtain ⟨bb,rfl⟩ := eL.surjective b
    obtain ⟨aa,haa⟩ := chart.2 bb
    exact ⟨eK aa,(compat aa).trans (congrArg eL haa)⟩

/-- A genuine closed Euclidean ball in any original Σ chart computes its point
restrictions by the integral star-convex theorem, at every point of the same ball. -/
theorem actualClosedBallSupportPoint_bijective (n : ℕ)
    (e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (inside : closedBall c r ⊆ e.target)
    (p : Y) (hp : p ∈ e.symm '' closedBall c r) :
    Bijective (supportRestrict n (singleton_subset_iff.mpr hp)) := by
  let _ : T2Space Y := GP031054.originalSigmaHausdorff x d G
  let K := closedBall c r
  have hc : IsCompact K := isCompact_closedBall c r
  have hp' : e p ∈ K := by
    rcases hp with ⟨q,hq,rfl⟩
    exact (e.right_inv (inside hq)).symm ▸ hq
  have hs : StarConvex ℝ (e p) K := (convex_closedBall c r).starConvex hp'
  have hbound : Bornology.IsBounded K := isBounded_closedBall
  let m := integralBoundedStarConvexLocalHomologyIso n hp' hs hbound
  have hm : Bijective (supportRestrict n (singleton_subset_iff.mpr hp')) := by
    change Bijective (integralRelativeHomologyMap n (ContinuousMap.id _) _)
    rw [←integralBoundedStarConvexLocalHomologyIso_hom n hp' hs hbound]
    exact m.toLinearEquiv.bijective
  let A := integralRelativeHomologyOpenPartialHomeomorphIso n e K hc inside
  have ps : p ∈ e.source := by
    rcases hp with ⟨q,hq,rfl⟩
    exact e.map_target (inside hq)
  let B := integralLocalHomologyOpenPartialHomeomorphIso n e p ps
  have compat (u : _) :
      B.toLinearEquiv (supportRestrict n (singleton_subset_iff.mpr hp) u) =
        supportRestrict n (singleton_subset_iff.mpr hp') (A.toLinearEquiv u) :=
    DFunLike.congr_fun (integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction
      n e K hc inside p hp) u
  constructor
  · intro a b hab
    exact A.toLinearEquiv.injective (hm.1 ((compat a).symm.trans
      ((congrArg B.toLinearEquiv hab).trans (compat b))))
  · intro b
    obtain ⟨u,hu⟩ := hm.2 (B.toLinearEquiv b)
    obtain ⟨a,ha⟩ := A.toLinearEquiv.surjective u
    exact ⟨a,B.toLinearEquiv.injective ((compat a).trans
      ((congrArg (supportRestrict n (singleton_subset_iff.mpr hp')) ha).trans hu))⟩

#print axioms actualClosedBallSupportPoint_bijective
#print axioms actualCompactChartExcision
#print axioms actualCompactChartExcision_natural
#print axioms actualCompactChartSupport_restrict_bijective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualChartBallSupport

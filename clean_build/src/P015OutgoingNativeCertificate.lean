import P015OutgoingNativeJets

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open GG01 GG02 GG25Canonical GC03 GG02.Native911

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)} {hn : 0 < n}
  {g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ}
  {β : ℝ} {p : Completion.Surface d.disk} {a : axisPlane}
  (N : OriginalOutgoing933Window x d n S hn g β p a) (q₀ : axisBox a N.radius)

theorem outgoingD5CapReadout_mfderiv (v : Model 4) (hv : v ∈ outgoingD5SourceOpen N q₀) :
    letI := capFilledChartedSpace x d n hn
    mfderiv 𝓘(ℝ,Model 4) (modelWithCornersEuclideanHalfSpace 4)
      (outgoingD5ProductCapReadout N q₀) v =
    mfderiv 𝓘(ℝ,Model 4) (modelWithCornersEuclideanHalfSpace 4)
      (outgoingD5NativeForward N q₀) v := by
  letI := capFilledChartedSpace x d n hn
  exact (outgoingD5ProductCapReadout_germ N q₀ v hv).mfderiv_eq

/-- The first original tangent slot identity, now for the literal product-cap readout. -/
theorem outgoingD5CapReadout_tangent_leftInv (v : Model 4) (hv : v ∈ outgoingD5SourceOpen N q₀) :
    letI := capFilledChartedSpace x d n hn
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) 𝓘(ℝ,Model 4)
      (outgoingD5NativeInverse N q₀) (outgoingD5ProductCapReadout N q₀ v)).comp
      (mfderiv 𝓘(ℝ,Model 4) (modelWithCornersEuclideanHalfSpace 4)
        (outgoingD5ProductCapReadout N q₀) v) = ContinuousLinearMap.id ℝ (Model 4) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  rw [outgoingD5ProductCapReadout_on N q₀ hv,outgoingD5CapReadout_mfderiv N q₀ v hv]
  exact (N.nativeSlots q₀).1 v hv

/-- The inverse original tangent slot identity on the same actual native cap target. -/
theorem outgoingD5CapReadout_tangent_rightInv (v : CapFilledCarrier x d n)
    (hv : v ∈ outgoingD5TargetOpen N q₀) :
    letI := capFilledChartedSpace x d n hn
    (mfderiv 𝓘(ℝ,Model 4) (modelWithCornersEuclideanHalfSpace 4)
      (outgoingD5ProductCapReadout N q₀) (outgoingD5NativeInverse N q₀ v)).comp
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) 𝓘(ℝ,Model 4)
        (outgoingD5NativeInverse N q₀) v) = ContinuousLinearMap.id ℝ E4 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hi := outgoingD5Inverse_mem N q₀ ⟨v,hv⟩
  rw [outgoingD5CapReadout_mfderiv N q₀ _ hi]
  exact (N.nativeSlots q₀).2.1 v hv

def outgoingD5SourceOrientationCoefficient
    (_N : OriginalOutgoing933Window x d n S hn g β p a) (v : Coord 4) : ℝ :=
  normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart
    (normalUniformizingCoordinates n (original891SourceFrame v))

/-- Original outgoing target orientation, with its required negative cap-chart sign. -/
def outgoingD5TargetOrientationCoefficient (v : Coord 4) : ℝ :=
  -(sc02ChartSign x d n hn (outgoing865SameInteriorLift x d n hn N.L q₀)
    (original891TargetFrame v))

theorem outgoingD5_original_signed_jacobian :
    ContinuousOn (calibrated904 (outgoingD5CoordinatePair N q₀)
      (outgoingD5SourceOrientationCoefficient N) (outgoingD5TargetOrientationCoefficient N q₀))
      (N.nativeDomain q₀) ∧
    ∀ v ∈ N.nativeDomain q₀,
      0 < calibrated904 (outgoingD5CoordinatePair N q₀)
        (outgoingD5SourceOrientationCoefficient N) (outgoingD5TargetOrientationCoefficient N q₀) v ∧
      calibrated904 (outgoingD5CoordinatePair N q₀).symm
        (outgoingD5TargetOrientationCoefficient N q₀) (outgoingD5SourceOrientationCoefficient N)
        (outgoingD5CoordinatePair N q₀ v) =
        (calibrated904 (outgoingD5CoordinatePair N q₀)
          (outgoingD5SourceOrientationCoefficient N) (outgoingD5TargetOrientationCoefficient N q₀) v)⁻¹ ∧
      0 < calibrated904 (outgoingD5CoordinatePair N q₀).symm
        (outgoingD5TargetOrientationCoefficient N q₀) (outgoingD5SourceOrientationCoefficient N)
        (outgoingD5CoordinatePair N q₀ v) := N.nativeSignedJacobian q₀

theorem outgoingD5Product_signed_jacobian_eq (v : Coord 4) (hv : v ∈ N.nativeDomain q₀) :
    calibrated904 (outgoingD5ProductCoordinateMap N q₀)
      (outgoingD5SourceOrientationCoefficient N) (outgoingD5TargetOrientationCoefficient N q₀) v =
    calibrated904 (outgoingD5CoordinatePair N q₀)
      (outgoingD5SourceOrientationCoefficient N) (outgoingD5TargetOrientationCoefficient N q₀) v := by
  have h := outgoingD5ProductCoordinateMap_germ N q₀ v hv
  unfold calibrated904
  rw [h.self_of_nhds,h.fderiv_eq]

/-- The actual product-cap coordinate expression has the stored original positive
signed Jacobian; the physical target sign is not replaced by an absolute value. -/
theorem outgoingD5Product_signed_jacobian_positive (v : Coord 4) (hv : v ∈ N.nativeDomain q₀) :
    0 < calibrated904 (outgoingD5ProductCoordinateMap N q₀)
      (outgoingD5SourceOrientationCoefficient N) (outgoingD5TargetOrientationCoefficient N q₀) v := by
  rw [outgoingD5Product_signed_jacobian_eq N q₀ v hv]
  exact (outgoingD5_original_signed_jacobian N q₀).2 v hv |>.1

/-- Exact original positive-deck readback, for arbitrary iterates in the two actual chart sources. -/
theorem outgoingD5Product_cap_deck (q : axisBox a N.radius) (j : ℕ)
    (hq : originalBoxPos q ∈ outgoingD5SourceOpen N q₀)
    (hj : originalBoxPos ((full779_positive n)^[j] q) ∈ outgoingD5SourceOpen N q₀) :
    (outgoingFullCapHomeomorph x d n hn
      (outgoingD5ProductForward N q₀ ⟨originalBoxPos ((full779_positive n)^[j] q),hj⟩)).val =
    (capFilledPositiveDeck x d n)^[j]
      (outgoingFullCapHomeomorph x d n hn
        (outgoingD5ProductForward N q₀ ⟨originalBoxPos q,hq⟩)).val := by
  rw [outgoingD5ProductForward_cap,outgoingD5ProductForward_cap,
    outgoingD5Forward_original N q₀ _ hj,outgoingD5Forward_original N q₀ q hq]
  exact N.deck.1 q j

theorem outgoingD5Product_deck_sameClock (q : axisBox a N.radius) (j : ℕ)
    (hq : originalBoxPos q ∈ outgoingD5SourceOpen N q₀)
    (hj : originalBoxPos ((full779_positive n)^[j] q) ∈ outgoingD5SourceOpen N q₀) :
    (outgoingD5ProductForward N q₀ ⟨originalBoxPos ((full779_positive n)^[j] q),hj⟩).2 =
      (outgoingD5ProductForward N q₀ ⟨originalBoxPos q,hq⟩).2 := by
  rw [outgoingD5ProductForward_sameClock,outgoingD5ProductForward_sameClock]
  exact congrArg Prod.snd (N.deck.2.1 q j)

/-- The original accepted β in the stored D5 prefix is retained verbatim. -/
theorem outgoingD5Product_original_beta (q : punctBox (a := a) (R := N.radius))
    (hq : originalBoxPos (incDiskBox q) ∈ outgoingD5SourceOpen N q₀) :
    (outgoingD5ProductForward N q₀ ⟨originalBoxPos (incDiskBox q),hq⟩).2.val < β := by
  rw [outgoingD5ProductForward_sameClock]
  obtain ⟨R,hR,U,ou,E₀,le,W,ow,wu,F,ag,act,agree,inv⟩ := N.originalPrefix
  rw [agree q]
  exact act q

#print axioms outgoingD5CapReadout_tangent_leftInv
#print axioms outgoingD5CapReadout_tangent_rightInv
#print axioms outgoingD5Product_signed_jacobian_positive
#print axioms outgoingD5Product_cap_deck
#print axioms outgoingD5Product_original_beta

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original

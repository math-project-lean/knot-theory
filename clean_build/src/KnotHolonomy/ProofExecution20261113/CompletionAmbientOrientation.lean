import KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas
import KnotHolonomy.ProofExecution20261113.CompletionNativeImmersions
import KnotHolonomy.ProofExecution20261113.PositiveTopFormGluing
import KnotHolonomy.ProofExecution20261113.CompletionAttachTopology
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalOrientationCoefficients
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Incomplete ambient orientation development. No global orientation is claimed:
N1–N5 must construct the certificate from the original data. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxErrors 20
open Set Function Filter Bundle Manifold Module Topology IsManifold
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.InteriorManifoldCharting
open KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
namespace KnotHolonomy.ProofExecution20261113.CompletionAmbientOrientation
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
run_cmd do let e ← IO.getStderr; e.putStrLn "B94A:BEGIN:NOT_PASS"; e.flush

/-- The exact original orientation atlas, applied to the actual disk. -/
private theorem original_atlas_applied :
    ∀ {K : Representative} (d : ImmersedDisk K),
    (∀ p : GlobalBlowup d, ∃ a : GlobalBlowupPieces d, p ∈ (globalPieceChart d a).source) ∧
    (∀ a : GlobalBlowupPieces d, ContinuousOn (globalOrientationCoefficient d a) ((globalPieceChart d a).extend (𝓡∂ 4)).target) ∧
    (∀ a : GlobalBlowupPieces d, ∀ v ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target, globalOrientationCoefficient d a v ≠ 0) ∧
    (∀ a b : GlobalBlowupPieces d, ∀ v ∈ globalOrientationTransitionDomain d a b,
      0 < globalOrientationCoefficient d a v * globalOrientationCoefficient d b (globalOrientationTransition d a b v) *
        LinearMap.det (fderivWithin ℝ (globalOrientationTransition d a b) (range (𝓡∂ 4)) v).toLinearMap) :=
  fun {K} d => actual_global_oriented_atlas d

/-- The orientation coefficient determines a sign, without changing its value. -/
private def coefficientSign (c : ℝ) : ℝ := if 0 < c then 1 else -1

/-- Replacing a nonzero coefficient by its sign preserves the original
positive determinant predicate. -/
private theorem coefficient_sign_positive_iff (c t : ℝ) (hc : c ≠ 0) :
    0 < coefficientSign c * t ↔ 0 < c * t := by
  by_cases hp : 0 < c
  · simp only [coefficientSign, if_pos hp, one_mul]
    constructor <;> intro h <;> nlinarith
  · have hn : c < 0 := lt_of_le_of_ne (le_of_not_gt hp) hc
    simp only [coefficientSign, if_neg hp, neg_one_mul]
    constructor <;> intro h <;> nlinarith

/-- Sign is multiplicative on the two nonzero original coefficients. -/
private theorem coefficientSign_mul (c d : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) :
    coefficientSign (c * d) = coefficientSign c * coefficientSign d := by
  rcases lt_or_gt_of_ne hc with hcneg | hcpos <;>
    rcases lt_or_gt_of_ne hd with hdneg | hdpos
  · have hp : 0 < c * d := mul_pos_of_neg_of_neg hcneg hdneg
    simp [coefficientSign, hp, not_lt_of_ge (le_of_lt hcneg),
      not_lt_of_ge (le_of_lt hdneg)]
  · have hn : c * d < 0 := mul_neg_of_neg_of_pos hcneg hdpos
    simp [coefficientSign, not_lt_of_ge (le_of_lt hn),
      not_lt_of_ge (le_of_lt hcneg), hdpos]
  · have hn : c * d < 0 := mul_neg_of_pos_of_neg hcpos hdneg
    simp [coefficientSign, not_lt_of_ge (le_of_lt hn), hcpos,
      not_lt_of_ge (le_of_lt hdneg)]
  · have hp : 0 < c * d := mul_pos hcpos hdpos
    simp [coefficientSign, hp, hcpos, hdpos]

/-- The weighted positive overlap gives the corresponding signed Jacobian
positivity once both original coefficients are known nonzero. -/
private theorem signed_overlap_positive (c d t : ℝ) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : 0 < c * d * t) : 0 < coefficientSign c * coefficientSign d * t := by
  have hs := (coefficient_sign_positive_iff (c * d) t (mul_ne_zero hc hd)).2 h
  simpa only [coefficientSign_mul c d hc hd] using hs

/-- The original weighted-overlap theorem itself supplies nonzero factors,
so every actual original transition has a positive signed Jacobian. -/
private theorem original_signed_overlap {K : Representative} (d : ImmersedDisk K)
    (a b : GlobalBlowupPieces d) (x : Model 4)
    (hx : x ∈ globalOrientationTransitionDomain d a b) :
    0 < coefficientSign (globalOrientationCoefficient d a x) *
      coefficientSign (globalOrientationCoefficient d b (globalOrientationTransition d a b x)) *
      LinearMap.det (fderivWithin ℝ (globalOrientationTransition d a b)
        (range (𝓡∂ 4)) x).toLinearMap := by
  have h := (original_atlas_applied d).2.2.2 a b x hx
  have ha : globalOrientationCoefficient d a x ≠ 0 := by
    intro hz
    rw [hz] at h
    simp at h
  have hb : globalOrientationCoefficient d b (globalOrientationTransition d a b x) ≠ 0 := by
    intro hz
    rw [hz] at h
    simp at h
  exact signed_overlap_positive _ _ _ ha hb h

/-- For an actual point in two original global chart sources, the first
extended coordinate lies in the exact original transition domain, including
boundary points. -/
private theorem original_transition_domain_at_point {K : Representative}
    (d : ImmersedDisk K) (a b : GlobalBlowupPieces d) (p : GlobalBlowup d)
    (ha : p ∈ (globalPieceChart d a).source) (hb : p ∈ (globalPieceChart d b).source) :
    ((globalPieceChart d a).extend (𝓡∂ 4)) p ∈ globalOrientationTransitionDomain d a b := by
  have he : (𝓡∂ 4).symm (((globalPieceChart d a).extend (𝓡∂ 4)) p) =
      globalPieceChart d a p := by
    change (𝓡∂ 4).symm ((𝓡∂ 4) (globalPieceChart d a p)) = globalPieceChart d a p
    exact (𝓡∂ 4).left_inv _
  constructor
  · change (𝓡∂ 4).symm (((globalPieceChart d a).extend (𝓡∂ 4)) p) ∈
      ((globalPieceChart d a).symm ≫ₕ globalPieceChart d b).source
    rw [he]
    refine ⟨(globalPieceChart d a).map_source ha, ?_⟩
    simpa [(globalPieceChart d a).left_inv ha] using hb
  · exact ⟨globalPieceChart d a p, rfl⟩

/-- The original transition sends the actual first chart coordinate to the
actual second chart coordinate. -/
private theorem original_transition_at_point {K : Representative}
    (d : ImmersedDisk K) (a b : GlobalBlowupPieces d) (p : GlobalBlowup d)
    (ha : p ∈ (globalPieceChart d a).source) :
    globalOrientationTransition d a b (((globalPieceChart d a).extend (𝓡∂ 4)) p) =
      ((globalPieceChart d b).extend (𝓡∂ 4)) p := by
  change (𝓡∂ 4) (globalPieceChart d b ((globalPieceChart d a).symm
      ((𝓡∂ 4).symm ((𝓡∂ 4) (globalPieceChart d a p))))) =
    (𝓡∂ 4) (globalPieceChart d b p)
  rw [(𝓡∂ 4).left_inv, (globalPieceChart d a).left_inv ha]

/-- The original weighted transition has exactly the chain-rule action on
every tangent vector, using within derivatives at the original boundary. -/
private theorem original_transition_derivative_on_vector {K : Representative}
    (d : ImmersedDisk K) (a b : GlobalBlowupPieces d) (p : GlobalBlowup d)
    (ha : p ∈ (globalPieceChart d a).source) (hb : p ∈ (globalPieceChart d b).source)
    (v : TangentSpace (𝓡∂ 4) p) :
    mvfderiv (𝓡∂ 4) ((globalPieceChart d b).extend (𝓡∂ 4)) p v =
      fderivWithin ℝ (globalOrientationTransition d a b) (range (𝓡∂ 4))
        (((globalPieceChart d a).extend (𝓡∂ 4)) p)
        (mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p v) := by
  let ea := globalPieceChart d a
  let eb := globalPieceChart d b
  let x := (ea.extend (𝓡∂ 4)) p
  have hma : ea ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hmb : eb ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨b, rfl⟩
  have hxs : p ∈ (ea.extend (𝓡∂ 4)).source := by
    simpa [OpenPartialHomeomorph.extend_source, ea] using ha
  have hxt : x ∈ (ea.extend (𝓡∂ 4)).target := (ea.extend (𝓡∂ 4)).map_source hxs
  have hleft : (ea.extend (𝓡∂ 4)).symm x = p := (ea.extend (𝓡∂ 4)).left_inv hxs
  have hg : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, Model 4) (eb.extend (𝓡∂ 4))
      ((ea.extend (𝓡∂ 4)).symm x) := by
    rw [hleft]
    exact eb.mdifferentiableAt_extend hmb hb
  have hf := mdifferentiableWithinAt_extend_symm hma hxt
  have hu := (𝓡∂ 4).uniqueMDiffOn x (ea.extend_target_subset_range hxt)
  have hcomp := mvfderiv_comp_mfderivWithin x hg hf hu
  rw [mvfderivWithin_eq_fderivWithin] at hcomp
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  have hback : (mfderivWithin 𝓘(ℝ, Model 4) (𝓡∂ 4)
      (ea.extend (𝓡∂ 4)).symm (range (𝓡∂ 4)) x)
      (e.symm (mvfderiv (𝓡∂ 4) (ea.extend (𝓡∂ 4)) p v)) = v := by
    have h := congrArg (fun T => T v) (mfderivWithin_extend_symm_comp_mfderiv_extend' hma ha)
    simp only [ContinuousLinearMap.comp_apply] at h
    change _ = v at h
    have hE : e.symm (mvfderiv (𝓡∂ 4) (ea.extend (𝓡∂ 4)) p v) =
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, Model 4) (ea.extend (𝓡∂ 4)) p) v := by
      change e.symm (e ((mfderiv (𝓡∂ 4) 𝓘(ℝ, Model 4) (ea.extend (𝓡∂ 4)) p) v)) = _
      exact e.symm_apply_apply _
    rw [hE]
    simpa +instances only [x, TangentSpace] using h
  have heval := congrArg (fun T => T (e.symm (mvfderiv (𝓡∂ 4) (ea.extend (𝓡∂ 4)) p v))) hcomp
  have hfun : globalOrientationTransition d a b = (eb.extend (𝓡∂ 4)) ∘ (ea.extend (𝓡∂ 4)).symm := by
    funext y
    simp [globalOrientationTransition, ea, eb, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.trans_apply, Function.comp_def]
  simp only [ContinuousLinearMap.comp_apply] at heval
  rw [hback, hleft] at heval
  have hE : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
      (e.symm (mvfderiv (𝓡∂ 4) (ea.extend (𝓡∂ 4)) p v)) =
      mvfderiv (𝓡∂ 4) (ea.extend (𝓡∂ 4)) p v := e.apply_symm_apply _
  change fderivWithin ℝ ((eb.extend (𝓡∂ 4)) ∘ (ea.extend (𝓡∂ 4)).symm)
    (range (𝓡∂ 4)) x (e (e.symm (mvfderiv (𝓡∂ 4) (ea.extend (𝓡∂ 4)) p v))) = _ at heval
  rw [e.apply_symm_apply] at heval
  simpa only [hfun, ea, eb, x] using heval.symm

/-- Weighted atlas overlap positivity carries any positive frame to the
other chart when the frame determinants obey the actual chain-rule equation. -/
private theorem weighted_overlap_preserves_positive (c d j t : ℝ)
    (hc : c ≠ 0) (hframe : 0 < c * t) (hoverlap : 0 < c * d * j) :
    0 < d * (j * t) := by
  have hsquare : 0 < c * c := mul_self_pos.mpr hc
  have hproduct : 0 < (c * c) * (d * (j * t)) := by
    have h := mul_pos hframe hoverlap
    convert h using 1 <;> ring
  exact (mul_pos_iff_of_pos_left hsquare).mp hproduct

/-- The original existential positive-frame definition is independent of
the chosen original global chart, including original boundary points. -/
private theorem positive_frame_in_every_original_chart {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) p) (hv : Completion.PositiveAmbientFrame d p v)
    (b : GlobalBlowupPieces d) (hb : p ∈ (globalPieceChart d b).source) :
    0 < globalOrientationCoefficient d b (((globalPieceChart d b).extend (𝓡∂ 4)) p) *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart d b).extend (𝓡∂ 4)) p (v i)) := by
  obtain ⟨a, ha, hframe⟩ := hv
  let x := ((globalPieceChart d a).extend (𝓡∂ 4)) p
  let J := fderivWithin ℝ (globalOrientationTransition d a b) (range (𝓡∂ 4)) x
  let va : Fin 4 → Model 4 := fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p (v i)
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hdomain : x ∈ globalOrientationTransitionDomain d a b := original_transition_domain_at_point d a b p ha hb
  have hoverlap := (original_atlas_applied d).2.2.2 a b x hdomain
  have htransition : globalOrientationTransition d a b x =
      ((globalPieceChart d b).extend (𝓡∂ 4)) p := original_transition_at_point d a b p ha
  rw [htransition] at hoverlap
  have hc : globalOrientationCoefficient d a x ≠ 0 := by
    intro hc0
    change 0 < globalOrientationCoefficient d a x * B.det va at hframe
    rw [hc0, zero_mul] at hframe
    exact (lt_irrefl (0 : ℝ)) hframe
  have hcoords : (fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart d b).extend (𝓡∂ 4)) p (v i)) =
      J.toLinearMap ∘ va := by
    funext i
    exact original_transition_derivative_on_vector d a b p ha hb (v i)
  have hdet : B.det (fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart d b).extend (𝓡∂ 4)) p (v i)) =
      LinearMap.det J.toLinearMap * B.det va := by
    rw [hcoords, B.det_comp]
  change 0 < globalOrientationCoefficient d b (((globalPieceChart d b).extend (𝓡∂ 4)) p) *
    B.det (fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart d b).extend (𝓡∂ 4)) p (v i))
  rw [hdet]
  exact weighted_overlap_preserves_positive _ _ _ _ hc hframe hoverlap

/-- Nonzero continuity makes the original coefficient sign locally constant
in the actual chart target, including relative boundary points. -/
private theorem coefficient_sign_eventually {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (s : Set X) (x : X)
    (hf : ContinuousWithinAt f s x) (hx : f x ≠ 0) :
    ∀ᶠ y in 𝓝[s] x, coefficientSign (f y) = coefficientSign (f x) := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · have he : ∀ᶠ y in 𝓝[s] x, f y < 0 :=
      hf.eventually (Iio_mem_nhds hn)
    filter_upwards [he] with y hy
    simp [coefficientSign, not_lt_of_ge (le_of_lt hy), not_lt_of_ge (le_of_lt hn)]
  · have he : ∀ᶠ y in 𝓝[s] x, 0 < f y :=
      hf.eventually (Ioi_mem_nhds hp)
    filter_upwards [he] with y hy
    simp [coefficientSign, hy, hp]

/-- N1 actual input: this sign stability is supplied by the original
weighted atlas at each point of the extended chart target. -/
private theorem original_coefficient_sign_eventually {K : Representative}
    (d : ImmersedDisk K) (a : GlobalBlowupPieces d)
    (x : Model 4) (hx : x ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target) :
    ∀ᶠ y in 𝓝[((globalPieceChart d a).extend (𝓡∂ 4)).target] x,
      coefficientSign (globalOrientationCoefficient d a y) =
        coefficientSign (globalOrientationCoefficient d a x) := by
  exact coefficient_sign_eventually _ _ _
    ((original_atlas_applied d).2.1 a x hx) ((original_atlas_applied d).2.2.1 a x hx)

/-- Every original core tangent space has an actual original positive frame.
It is constructed from the inverse derivative of an original atlas chart;
no positive-frame existence hypothesis is added. -/
private theorem original_positive_frame_exists {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) :
    ∃ v : Fin 4 → TangentSpace (𝓡∂ 4) p, Completion.PositiveAmbientFrame d p v := by
  classical
  obtain ⟨a, ha⟩ := (original_atlas_applied d).1 p
  let f := (globalPieceChart d a).extend (𝓡∂ 4)
  let c := globalOrientationCoefficient d a (f p)
  have ht : f p ∈ f.target := f.map_source (by simpa [f, OpenPartialHomeomorph.extend_source] using ha)
  have hc : c ≠ 0 := (original_atlas_applied d).2.2.1 a _ ht
  have hm : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  let L := mfderiv (𝓡∂ 4) 𝓘(ℝ, Model 4) f p
  have hL : L.IsInvertible := isInvertible_mfderiv_extend hm ha
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p)
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let z : Fin 4 → Model 4 := Function.update b 0 (coefficientSign c • b 0)
  let v : Fin 4 → TangentSpace (𝓡∂ 4) p := fun i => L.inverse (e.symm (z i))
  have hz : (fun i => mvfderiv (𝓡∂ 4) f p (v i)) = z := by
    funext i
    change e (L (L.inverse (e.symm (z i)))) = z i
    rw [hL.self_apply_inverse, e.apply_symm_apply]
  have hd : b.det z = coefficientSign c := by
    simp [z, Basis.det_self]
  have hpositive : 0 < c * coefficientSign c := by
    by_cases hp : 0 < c
    · simpa [coefficientSign, hp] using hp
    · have hn : c < 0 := lt_of_le_of_ne (le_of_not_gt hp) hc
      simpa [coefficientSign, hp] using (neg_pos.mpr hn)
  refine ⟨v, a, ha, ?_⟩
  change 0 < c * b.det (fun i => mvfderiv (𝓡∂ 4) f p (v i))
  rw [hz, hd]
  exact hpositive

/- An original positive frame is a genuine linearly independent tangent
frame; the proof uses its own original weighted determinant witness. -/
set_option backward.isDefEq.respectTransparency false in
private theorem original_positive_frame_independent {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) (v : Fin 4 → TangentSpace (𝓡∂ 4) p)
    (hv : Completion.PositiveAmbientFrame d p v) : LinearIndependent ℝ v := by
  obtain ⟨a, ha, hp⟩ := hv
  let L := mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hdet : b.det (fun i => L (v i)) ≠ 0 := by
    intro hz
    change 0 < globalOrientationCoefficient d a (((globalPieceChart d a).extend (𝓡∂ 4)) p) *
      b.det (fun i => L (v i)) at hp
    rw [hz, mul_zero] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  have hind : LinearIndependent ℝ (fun i => L (v i)) :=
    ((b.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr hdet)).1
  apply LinearIndependent.of_comp L.toLinearMap
  exact hind

/-- The exact original positive-frame witness also gives positivity for the
locally constant signed coordinate determinant at every point, including the
boundary. No new positivity assumption is introduced. -/
private theorem positive_frame_has_signed_chart {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) p)
    (hp : Completion.PositiveAmbientFrame d p v) :
    ∃ a : GlobalBlowupPieces d, p ∈ (globalPieceChart d a).source ∧
      0 < coefficientSign (globalOrientationCoefficient d a
            (((globalPieceChart d a).extend (𝓡∂ 4)) p)) *
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
          (fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p (v i)) := by
  rcases hp with ⟨a, ha, hpos⟩
  refine ⟨a, ha, ?_⟩
  have ht : ((globalPieceChart d a).extend (𝓡∂ 4)) p ∈
      ((globalPieceChart d a).extend (𝓡∂ 4)).target :=
    ((globalPieceChart d a).extend (𝓡∂ 4)).map_source (by
      simpa only [OpenPartialHomeomorph.extend_source] using ha)
  have hc := (original_atlas_applied d).2.2.1 a _ ht
  exact (coefficient_sign_positive_iff _ _ hc).2 hpos

/-- Ordered Euclidean 4-volume, a continuous alternating form on the actual
model. Continuity follows from the coordinate determinant. -/
private def orderedModel4Form : ContinuousAlternatingMap ℝ (Model 4) ℝ (Fin 4) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  refine { b.det with cont := ?_ }
  change Continuous (fun v : Fin 4 → Model 4 => b.det v)
  rw [show (fun v : Fin 4 → Model 4 => b.det v) =
      (fun v => Matrix.det (b.toMatrix v)) by
    funext v
    exact b.det_apply v]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simpa only [Basis.toMatrix_apply, Basis.coord_apply, Function.comp_def] using
    ((b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))

private theorem orderedModel4Form_apply (v : Fin 4 → Model 4) :
    orderedModel4Form v = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v := rfl

/-- Signed coordinate form on the original core tangent fiber. This is a
concrete local ingredient; extending it through the actual quotient remains N2. -/
private def coreChartForm {K : Representative} (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (p : GlobalBlowup d) :
    ContinuousAlternatingMap ℝ (TangentSpace (𝓡∂ 4) p) ℝ (Fin 4) :=
  coefficientSign (globalOrientationCoefficient d a
      (((globalPieceChart d a).extend (𝓡∂ 4)) p)) •
    orderedModel4Form.compContinuousLinearMap
      (mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p)

private theorem coreChartForm_apply {K : Representative} (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (p : GlobalBlowup d)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) p) :
    coreChartForm d a p v =
      coefficientSign (globalOrientationCoefficient d a
          (((globalPieceChart d a).extend (𝓡∂ 4)) p)) *
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
          (fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p (v i)) := by
  simp [coreChartForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    orderedModel4Form_apply, Function.comp_def]

/-- Every original positive frame admits a positive actual core-chart form. -/
private theorem positive_frame_has_positive_coreChartForm {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) p)
    (hp : Completion.PositiveAmbientFrame d p v) :
    ∃ a : GlobalBlowupPieces d, p ∈ (globalPieceChart d a).source ∧
      0 < coreChartForm d a p v := by
  obtain ⟨a, ha, hpos⟩ := positive_frame_has_signed_chart d p v hp
  exact ⟨a, ha, by simpa only [coreChartForm_apply] using hpos⟩

/-- The actual completion-fiber chart form, with a sign selected by a
coefficient. A compatible chart cover and the coefficient selections are
constructed by the still-open seam transport. -/
private def completionChartForm {K : Representative} (d : ImmersedDisk K)
    (c : ℝ) (chart : OpenPartialHomeomorph (Completion.Ambient d) (Model 4))
    (p : Completion.Ambient d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ContinuousAlternatingMap ℝ (TangentSpace (𝓡 4) p) ℝ (Fin 4) := by
  letI := (CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d).charts
  exact coefficientSign c • orderedModel4Form.compContinuousLinearMap
    (mvfderiv (𝓡 4) (chart.extend (𝓡 4)) p)

private theorem completionChartForm_apply {K : Representative} (d : ImmersedDisk K)
    (c : ℝ) (chart : OpenPartialHomeomorph (Completion.Ambient d) (Model 4))
    (p : Completion.Ambient d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ∀ v : Fin 4 → TangentSpace (𝓡 4) p,
      completionChartForm d c chart p v = coefficientSign c *
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
          (fun i => mvfderiv (𝓡 4) (chart.extend (𝓡 4)) p (v i)) := by
  letI := (CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d).charts
  intro v
  simp [completionChartForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    orderedModel4Form_apply, Function.comp_def]

/-- A continuous nonzero ratio cannot change its sign along a connected
seam-time interval. Instantiation with the actual transition ratio remains. -/
private theorem positive_on_preconnected_of_nonzero {X : Type*} [TopologicalSpace X]
    (s : Set X) (f : X → ℝ) (hs : IsPreconnected s) (hf : ContinuousOn f s)
    (hn : ∀ x ∈ s, f x ≠ 0) {a : X} (ha : a ∈ s) (hpos : 0 < f a)
    {b : X} (hb : b ∈ s) : 0 < f b := by
  by_contra h
  have hbneg : f b < 0 := lt_of_le_of_ne (le_of_not_gt h) (hn b hb)
  have hz : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hbneg, le_of_lt hpos⟩
  obtain ⟨x, hx, he⟩ := hs.intermediate_value hb ha hf hz
  exact hn x hx he

/-- A single negative sampling time exists for the entire original width. -/
private def seamSampleTime {K : Representative} (d : ImmersedDisk K) : Completion.SeamTime d :=
  ⟨-globalCollarWidth d / 2, by
    change -globalCollarWidth d < -globalCollarWidth d / 2
    linarith [(globalCollarWidth_properties d).1]⟩

private theorem seamSampleTime_negative {K : Representative} (d : ImmersedDisk K) :
    (seamSampleTime d : ℝ) < 0 := by
  change -globalCollarWidth d / 2 < 0
  linarith [(globalCollarWidth_properties d).1]

/-- The original B79 native product chart has exactly the sphere coordinate
and unchanged signed time. In particular, its forward expression is
independent of the time coordinate of the chart centre. -/
private theorem native_seam_chart_apply {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) :
    chartAt (ModelProd (Model 3) ℝ) p q =
      (chartAt (Model 3) p.1 q.1, (q.2 : ℝ)) := by
  simp [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_apply,
    TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe, chartAt_self_eq]
  rfl

private theorem native_seam_chart_independent_of_centre_time {K : Representative}
    (d : ImmersedDisk K) (a : UnitS3) (s t : Completion.SeamTime d)
    (q : UnitS3 × Completion.SeamTime d) :
    chartAt (ModelProd (Model 3) ℝ) (a, s) q =
      chartAt (ModelProd (Model 3) ℝ) (a, t) q := by
  rw [native_seam_chart_apply d, native_seam_chart_apply d]

/-- On the actual product-chart target the native transition is the angular
transition paired with identity in signed time. -/
private theorem native_seam_transition_formula {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) (x : Model 3 × ℝ)
    (hx : x ∈ (chartAt (ModelProd (Model 3) ℝ) p).target) :
    chartAt (ModelProd (Model 3) ℝ) q
        ((chartAt (ModelProd (Model 3) ℝ) p).symm x) =
      (chartAt (Model 3) q.1 ((chartAt (Model 3) p.1).symm x.1), x.2) := by
  let z := (chartAt (ModelProd (Model 3) ℝ) p).symm x
  have hz : z ∈ (chartAt (ModelProd (Model 3) ℝ) p).source :=
    (chartAt (ModelProd (Model 3) ℝ) p).map_target hx
  have hsource : z.1 ∈ (chartAt (Model 3) p.1).source := by
    rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source] at hz
    exact hz.1
  have heq : chartAt (ModelProd (Model 3) ℝ) p z = x :=
    (chartAt (ModelProd (Model 3) ℝ) p).right_inv hx
  rw [native_seam_chart_apply d] at heq
  have hangular : chartAt (Model 3) p.1 z.1 = x.1 := congrArg Prod.fst heq
  have htime : (z.2 : ℝ) = x.2 := congrArg Prod.snd heq
  have hinv : (chartAt (Model 3) p.1).symm x.1 = z.1 := by
    rw [← hangular]
    exact (chartAt (Model 3) p.1).left_inv hsource
  change chartAt (ModelProd (Model 3) ℝ) q z = _
  rw [native_seam_chart_apply d, hinv, htime]

/-- Fixing the angular centre fixes one B79 native chart that covers every
actual seam time at every point in that sphere-chart source. -/
private theorem native_sample_chart_source {K : Representative} (d : ImmersedDisk K)
    (a s : UnitS3) (t : Completion.SeamTime d)
    (hs : s ∈ (chartAt (Model 3) a).source) :
    (s, t) ∈ (chartAt (ModelProd (Model 3) ℝ) (a, seamSampleTime d)).source := by
  rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source]
  refine ⟨hs, ?_⟩
  simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]

private theorem outer_sample_chart_covers_full_time {K : Representative} (d : ImmersedDisk K)
    (a s : UnitS3) (t : Completion.SeamTime d)
    (hs : s ∈ (chartAt (Model 3) a).source) :
    Completion.outerSeam d (s, t) ∈
      (CompletionAmbientSmoothAtlas.outerSeamChart d (a, seamSampleTime d)).source := by
  rw [CompletionAmbientSmoothAtlas.outerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨(s, t), ?_, rfl⟩
  have hn := native_sample_chart_source d a s t hs
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hn, by simp⟩

private theorem inner_sample_chart_covers_full_time {K : Representative} (d : ImmersedDisk K)
    (a s : UnitS3) (t : Completion.SeamTime d)
    (hs : s ∈ (chartAt (Model 3) a).source) :
    Completion.innerSeam d (s, t) ∈
      (CompletionAmbientSmoothAtlas.innerSeamChart d (a, seamSampleTime d)).source := by
  rw [CompletionAmbientSmoothAtlas.innerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨(s, t), ?_, rfl⟩
  have hn := native_sample_chart_source d a s t hs
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hn, by simp⟩

/-- The fixed negative slice is an actual original core interior point on
each side, not a separately postulated orientation input. -/
private def outerSampleCore {K : Representative} (d : ImmersedDisk K) (s : UnitS3) :
    InteriorCarrier 4 (GlobalBlowup d) :=
  ⟨globalOuterCollar d (s, Completion.compactSeamTime d (seamSampleTime d)
      (le_of_lt (seamSampleTime_negative d))), by
    apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    rw [globalOuterCollar_boundary_iff_zero]
    change -(seamSampleTime d : ℝ) ≠ 0
    exact neg_ne_zero.mpr (ne_of_lt (seamSampleTime_negative d))⟩

private def innerSampleCore {K : Representative} (d : ImmersedDisk K) (s : UnitS3) :
    InteriorCarrier 4 (GlobalBlowup d) :=
  ⟨globalInnerCollar d (s, Completion.compactSeamTime d (seamSampleTime d)
      (le_of_lt (seamSampleTime_negative d))), by
    apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    rw [globalInnerCollar_boundary_iff_zero]
    change -(seamSampleTime d : ℝ) ≠ 0
    exact neg_ne_zero.mpr (ne_of_lt (seamSampleTime_negative d))⟩

private theorem outer_sample_identification {K : Representative} (d : ImmersedDisk K)
    (s : UnitS3) :
    Completion.ambientCore d (outerSampleCore d s).val =
      Completion.outerSeam d (s, seamSampleTime d) := by
  simp [outerSampleCore, Completion.outerSeam, le_of_lt (seamSampleTime_negative d)]

private theorem inner_sample_identification {K : Representative} (d : ImmersedDisk K)
    (s : UnitS3) :
    Completion.ambientCore d (innerSampleCore d s).val =
      Completion.innerSeam d (s, seamSampleTime d) := by
  simp [innerSampleCore, Completion.innerSeam, le_of_lt (seamSampleTime_negative d)]

/-- Original collar time is transported without changing the width; the
closed endpoint r=0 maps to the actual seam t=0. -/
private def collarNegativeTime {K : Representative} (d : ImmersedDisk K)
    (r : CollarTime (globalCollarWidth d)) : Completion.SeamTime d :=
  ⟨-(r : ℝ), by
    change -globalCollarWidth d < -(r : ℝ)
    linarith [r.property.2]⟩

private theorem outer_collar_exact_seam {K : Representative} (d : ImmersedDisk K)
    (s : UnitS3) (r : CollarTime (globalCollarWidth d)) :
    Completion.outerSeam d (s, collarNegativeTime d r) =
      Completion.ambientCore d (globalOuterCollar d (s, r)) := by
  have ht : -(r : ℝ) ≤ 0 := neg_nonpos.mpr r.property.1
  simp [Completion.outerSeam, collarNegativeTime, Completion.compactSeamTime, ht]

private theorem inner_collar_exact_seam {K : Representative} (d : ImmersedDisk K)
    (s : UnitS3) (r : CollarTime (globalCollarWidth d)) :
    Completion.innerSeam d (s, collarNegativeTime d r) =
      Completion.ambientCore d (globalInnerCollar d (s, r)) := by
  have ht : -(r : ℝ) ≤ 0 := neg_nonpos.mpr r.property.1
  simp [Completion.innerSeam, collarNegativeTime, Completion.compactSeamTime, ht]

/-- The determinant of an angular transition times the unchanged signed
time is exactly the angular determinant. -/
private theorem angular_time_jacobian (f : Model 3 → Model 3) (u : Model 3) (t : ℝ)
    (hf : DifferentiableAt ℝ f u) :
    LinearMap.det (fderiv ℝ (Prod.map f id) (u, t)).toLinearMap =
      LinearMap.det (fderiv ℝ f u).toLinearMap := by
  have hderiv : fderiv ℝ (Prod.map f id) (u, t) =
      (fderiv ℝ f u).prodMap (ContinuousLinearMap.id ℝ ℝ) :=
    (HasFDerivAt.prodMap (u, t) hf.hasFDerivAt (hasFDerivAt_id t)).fderiv
  rw [hderiv]
  change LinearMap.det ((fderiv ℝ f u).toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]

/-- Pointwise formula for the very product chart used in B79, including
the original ordered product-to-Model-4 map. -/
private theorem b79_product_transition_formula {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) (x : Model 4)
    (hx : x ∈ (((chartAt (ModelProd (Model 3) ℝ) p).trans
        CompletionAmbientSmoothAtlas.productToModel4.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
      (chartAt (ModelProd (Model 3) ℝ) q).trans
        CompletionAmbientSmoothAtlas.productToModel4.toHomeomorph.toOpenPartialHomeomorph).source) :
    (((chartAt (ModelProd (Model 3) ℝ) p).trans
        CompletionAmbientSmoothAtlas.productToModel4.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
      (chartAt (ModelProd (Model 3) ℝ) q).trans
        CompletionAmbientSmoothAtlas.productToModel4.toHomeomorph.toOpenPartialHomeomorph) x =
      CompletionAmbientSmoothAtlas.productToModel4
        (chartAt (Model 3) q.1 ((chartAt (Model 3) p.1).symm
          (CompletionAmbientSmoothAtlas.productToModel4.symm x).1),
          (CompletionAmbientSmoothAtlas.productToModel4.symm x).2) := by
  have ht : CompletionAmbientSmoothAtlas.productToModel4.symm x ∈
      (chartAt (ModelProd (Model 3) ℝ) p).target := by
    simpa [OpenPartialHomeomorph.trans_source] using hx.1
  have h := native_seam_transition_formula d p q
    (CompletionAmbientSmoothAtlas.productToModel4.symm x) ht
  change CompletionAmbientSmoothAtlas.productToModel4
    (chartAt (ModelProd (Model 3) ℝ) q
      ((chartAt (ModelProd (Model 3) ℝ) p).symm (CompletionAmbientSmoothAtlas.productToModel4.symm x))) = _
  exact congrArg CompletionAmbientSmoothAtlas.productToModel4 h

/-- The same formula is the actual outer quotient chart transition; the
seam embedding cancels on its true overlap. -/
private theorem outer_actual_transition_formula {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) (x : Model 4)
    (hx : x ∈ ((CompletionAmbientSmoothAtlas.outerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.outerSeamChart d q).source) :
    ((CompletionAmbientSmoothAtlas.outerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.outerSeamChart d q) x =
      CompletionAmbientSmoothAtlas.productToModel4
        (chartAt (Model 3) q.1 ((chartAt (Model 3) p.1).symm
          (CompletionAmbientSmoothAtlas.productToModel4.symm x).1),
          (CompletionAmbientSmoothAtlas.productToModel4.symm x).2) := by
  have hp : x ∈ (((chartAt (ModelProd (Model 3) ℝ) p).trans
        CompletionAmbientSmoothAtlas.productToModel4.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
      (chartAt (ModelProd (Model 3) ℝ) q).trans
        CompletionAmbientSmoothAtlas.productToModel4.toHomeomorph.toOpenPartialHomeomorph).source := by
    simpa [CompletionAmbientSmoothAtlas.outerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_trans] using hx
  simpa [CompletionAmbientSmoothAtlas.outerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_trans] using
    b79_product_transition_formula d p q x hp

/-- The inner quotient chart has the identical native product transition. -/
private theorem inner_actual_transition_formula {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) (x : Model 4)
    (hx : x ∈ ((CompletionAmbientSmoothAtlas.innerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.innerSeamChart d q).source) :
    ((CompletionAmbientSmoothAtlas.innerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.innerSeamChart d q) x =
      CompletionAmbientSmoothAtlas.productToModel4
        (chartAt (Model 3) q.1 ((chartAt (Model 3) p.1).symm
          (CompletionAmbientSmoothAtlas.productToModel4.symm x).1),
          (CompletionAmbientSmoothAtlas.productToModel4.symm x).2) := by
  have hp : x ∈ (((chartAt (ModelProd (Model 3) ℝ) p).trans
        CompletionAmbientSmoothAtlas.productToModel4.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
      (chartAt (ModelProd (Model 3) ℝ) q).trans
        CompletionAmbientSmoothAtlas.productToModel4.toHomeomorph.toOpenPartialHomeomorph).source := by
    simpa [CompletionAmbientSmoothAtlas.innerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_trans] using hx
  simpa [CompletionAmbientSmoothAtlas.innerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_trans] using
    b79_product_transition_formula d p q x hp

/-- The actual B79 ordered product-to-Model-4 equivalence conjugates the
block angular/time derivative without changing its determinant. -/
private theorem b79_conjugated_angular_det (L : Model 3 →L[ℝ] Model 3) :
    LinearMap.det
      (CompletionAmbientSmoothAtlas.productToModel4.toLinearEquiv.toLinearMap ∘ₗ
        (L.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ∘ₗ
        CompletionAmbientSmoothAtlas.productToModel4.toLinearEquiv.symm.toLinearMap) =
      LinearMap.det L.toLinearMap := by
  rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

/-- Jacobian of the actual B79 conjugated angular × time map. -/
private theorem b79_product_jacobian (f : Model 3 → Model 3) (x : Model 4)
    (hf : DifferentiableAt ℝ f (CompletionAmbientSmoothAtlas.productToModel4.symm x).1) :
    LinearMap.det (fderiv ℝ (fun y : Model 4 =>
      CompletionAmbientSmoothAtlas.productToModel4
        (f (CompletionAmbientSmoothAtlas.productToModel4.symm y).1,
          (CompletionAmbientSmoothAtlas.productToModel4.symm y).2)) x).toLinearMap =
      LinearMap.det (fderiv ℝ f (CompletionAmbientSmoothAtlas.productToModel4.symm x).1).toLinearMap := by
  let C := CompletionAmbientSmoothAtlas.productToModel4
  let y := C.symm x
  have hprod := HasFDerivAt.prodMap y hf.hasFDerivAt (hasFDerivAt_id y.2)
  have hback := C.symm.toContinuousLinearMap.hasFDerivAt (x := x)
  have hforward := C.toContinuousLinearMap.hasFDerivAt (x := (f y.1, y.2))
  have hcalc := hforward.comp x (hprod.comp x hback)
  have hderiv : fderiv ℝ (fun z : Model 4 => C (f (C.symm z).1, (C.symm z).2)) x =
      C.toContinuousLinearMap.comp
        (((fderiv ℝ f y.1).prodMap (ContinuousLinearMap.id ℝ ℝ)).comp C.symm.toContinuousLinearMap) := by
    simpa [Function.comp_def, Prod.map, id_eq, y, C] using hcalc.fderiv
  rw [hderiv]
  change LinearMap.det (C.toLinearEquiv.toLinearMap ∘ₗ
    ((fderiv ℝ f y.1).toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ∘ₗ
    C.toLinearEquiv.symm.toLinearMap) = _
  exact b79_conjugated_angular_det (fderiv ℝ f y.1)

/-- A B79 product-chart overlap is an actual sphere angular-chart overlap
after applying the inverse ordered product map. -/
private theorem b79_product_overlap_angular_source {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) (x : Model 4)
    (hx : x ∈ (((chartAt (ModelProd (Model 3) ℝ) p).trans
        CompletionAmbientSmoothAtlas.productToModel4.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
      (chartAt (ModelProd (Model 3) ℝ) q).trans
        CompletionAmbientSmoothAtlas.productToModel4.toHomeomorph.toOpenPartialHomeomorph).source) :
    (CompletionAmbientSmoothAtlas.productToModel4.symm x).1 ∈
      ((chartAt (Model 3) p.1).symm ≫ₕ chartAt (Model 3) q.1).source := by
  have hp : CompletionAmbientSmoothAtlas.productToModel4.symm x ∈
      (chartAt (ModelProd (Model 3) ℝ) p).target := by
    simpa [OpenPartialHomeomorph.trans_source] using hx.1
  have hq : (chartAt (ModelProd (Model 3) ℝ) p).symm
      (CompletionAmbientSmoothAtlas.productToModel4.symm x) ∈
      (chartAt (ModelProd (Model 3) ℝ) q).source := by
    simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.coe_trans_symm] using hx.2
  have hn : CompletionAmbientSmoothAtlas.productToModel4.symm x ∈
      ((chartAt (ModelProd (Model 3) ℝ) p).symm ≫ₕ
        chartAt (ModelProd (Model 3) ℝ) q).source := ⟨hp, hq⟩
  rw [prodChartedSpace_chartAt, prodChartedSpace_chartAt,
    OpenPartialHomeomorph.prod_symm_trans_prod, OpenPartialHomeomorph.prod_source] at hn
  exact hn.1

private theorem sphere_chart_transition_differentiable (a b : UnitS3) (u : Model 3)
    (hu : u ∈ ((chartAt (Model 3) a).symm ≫ₕ chartAt (Model 3) b).source) :
    DifferentiableAt ℝ (fun x : Model 3 =>
      chartAt (Model 3) b ((chartAt (Model 3) a).symm x)) u := by
  have hs : ContDiffOn ℝ ∞ ((chartAt (Model 3) a).symm ≫ₕ chartAt (Model 3) b)
      (((chartAt (Model 3) a).symm ≫ₕ chartAt (Model 3) b).source) := by
    have h := contDiffOn_ext_coord_change (I := 𝓡 3) (n := ∞) b a
    simpa [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm] using h
  have hd := ((hs u hu).contDiffAt
    (((chartAt (Model 3) a).symm ≫ₕ chartAt (Model 3) b).open_source.mem_nhds hu)).differentiableAt (by simp)
  have hfun : (fun x : Model 3 =>
      chartAt (Model 3) b ((chartAt (Model 3) a).symm x)) =
      (⇑((chartAt (Model 3) a).symm ≫ₕ chartAt (Model 3) b) : Model 3 → Model 3) := by
    funext x
    rfl
  rw [hfun]
  with_reducible_and_instances
    exact hd

/-- Definitional abbreviations of the original Jacobians; no values or models change. -/
private def actualTransitionJacobian {K : Representative} (d : ImmersedDisk K)
    (c₁ c₂ : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) (x : Model 4) : ℝ :=
  LinearMap.det (fderiv ℝ (c₁.symm ≫ₕ c₂) x).toLinearMap

private def angularTransitionJacobian (a b : UnitS3) (u : Model 3) : ℝ :=
  LinearMap.det (fderiv ℝ (fun v : Model 3 =>
    chartAt (Model 3) b ((chartAt (Model 3) a).symm v)) u).toLinearMap

/-- The actual B79 native coordinate chart, before the open embedding. -/
private def b79NativeSeamChart {K : Representative} (d : ImmersedDisk K)
    (p : UnitS3 × Completion.SeamTime d) :
    OpenPartialHomeomorph (UnitS3 × Completion.SeamTime d) (Model 4) :=
  (chartAt (ModelProd (Model 3) ℝ) p).trans
    CompletionAmbientSmoothAtlas.productToModel4.toHomeomorph.toOpenPartialHomeomorph

/-- A single small generic lift fact is elaborated independently of the
    product-chart and determinant proof. -/
private theorem b79_lift_transition {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Nonempty Z]
    (f : X → Y) (hf : IsOpenEmbedding f) (e₁ e₂ : OpenPartialHomeomorph X Z) :
    (e₁.lift_openEmbedding hf).symm ≫ₕ (e₂.lift_openEmbedding hf) = e₁.symm ≫ₕ e₂ :=
  OpenPartialHomeomorph.lift_openEmbedding_trans e₁ e₂ hf

private theorem b79_outer_transition_eq {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) :
    (CompletionAmbientSmoothAtlas.outerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.outerSeamChart d q =
    (b79NativeSeamChart d p).symm ≫ₕ b79NativeSeamChart d q := by
  exact b79_lift_transition (Completion.outerSeam d) (completion_seam_open_embeddings d).1
    (b79NativeSeamChart d p) (b79NativeSeamChart d q)

private theorem b79_inner_transition_eq {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) :
    (CompletionAmbientSmoothAtlas.innerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.innerSeamChart d q =
    (b79NativeSeamChart d p).symm ≫ₕ b79NativeSeamChart d q := by
  exact b79_lift_transition (Completion.innerSeam d) (completion_seam_open_embeddings d).2.1
    (b79NativeSeamChart d p) (b79NativeSeamChart d q)

private theorem b79_native_angular_source {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) (x : Model 4)
    (hx : x ∈ ((b79NativeSeamChart d p).symm ≫ₕ b79NativeSeamChart d q).source) :
    (CompletionAmbientSmoothAtlas.productToModel4.symm x).1 ∈
      ((chartAt (Model 3) p.1).symm ≫ₕ chartAt (Model 3) q.1).source := by
  exact b79_product_overlap_angular_source d p q x hx

/-- Mathematically separate the eventual-equality transport of the Jacobian
    from obtaining the actual sphere overlap and the quotient germ. -/
private theorem b79_jacobian_of_product_germ (F : Model 4 → Model 4)
    (f : Model 3 → Model 3) (x : Model 4)
    (hf : DifferentiableAt ℝ f (CompletionAmbientSmoothAtlas.productToModel4.symm x).1)
    (heq : F =ᶠ[𝓝 x] (fun z : Model 4 => CompletionAmbientSmoothAtlas.productToModel4
      (f (CompletionAmbientSmoothAtlas.productToModel4.symm z).1,
        (CompletionAmbientSmoothAtlas.productToModel4.symm z).2))) :
    LinearMap.det (fderiv ℝ F x).toLinearMap =
      LinearMap.det (fderiv ℝ f (CompletionAmbientSmoothAtlas.productToModel4.symm x).1).toLinearMap := by
  have hj := congrArg (fun T : Model 4 →L[ℝ] Model 4 => LinearMap.det T.toLinearMap) heq.fderiv_eq
  exact hj.trans (b79_product_jacobian f x hf)

private theorem b79_outer_angular_source {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) (x : Model 4)
    (hx : x ∈ ((CompletionAmbientSmoothAtlas.outerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.outerSeamChart d q).source) :
    (CompletionAmbientSmoothAtlas.productToModel4.symm x).1 ∈
      ((chartAt (Model 3) p.1).symm ≫ₕ chartAt (Model 3) q.1).source := by
  have hn := hx
  rw [b79_outer_transition_eq d p q] at hn
  exact b79_native_angular_source d p q x hn

private theorem b79_outer_transition_germ {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) (x : Model 4)
    (hx : x ∈ ((CompletionAmbientSmoothAtlas.outerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.outerSeamChart d q).source) :
    (fun z : Model 4 => ((CompletionAmbientSmoothAtlas.outerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.outerSeamChart d q) z) =ᶠ[𝓝 x]
    (fun z : Model 4 => CompletionAmbientSmoothAtlas.productToModel4
      (chartAt (Model 3) q.1 ((chartAt (Model 3) p.1).symm
        (CompletionAmbientSmoothAtlas.productToModel4.symm z).1),
        (CompletionAmbientSmoothAtlas.productToModel4.symm z).2)) := by
  filter_upwards [((CompletionAmbientSmoothAtlas.outerSeamChart d p).symm ≫ₕ
    CompletionAmbientSmoothAtlas.outerSeamChart d q).open_source.mem_nhds hx] with z hz
  exact outer_actual_transition_formula d p q z hz

private theorem outer_actual_transition_jacobian {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) (x : Model 4)
    (hx : x ∈ ((CompletionAmbientSmoothAtlas.outerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.outerSeamChart d q).source) :
    actualTransitionJacobian d (CompletionAmbientSmoothAtlas.outerSeamChart d p)
      (CompletionAmbientSmoothAtlas.outerSeamChart d q) x =
    angularTransitionJacobian p.1 q.1 (CompletionAmbientSmoothAtlas.productToModel4.symm x).1 := by
  have hu := b79_outer_angular_source d p q x hx
  have hf := sphere_chart_transition_differentiable p.1 q.1
    (CompletionAmbientSmoothAtlas.productToModel4.symm x).1 hu
  have hg := b79_outer_transition_germ d p q x hx
  unfold actualTransitionJacobian angularTransitionJacobian
  exact b79_jacobian_of_product_germ _ _ x hf hg

private theorem b79_inner_angular_source {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) (x : Model 4)
    (hx : x ∈ ((CompletionAmbientSmoothAtlas.innerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.innerSeamChart d q).source) :
    (CompletionAmbientSmoothAtlas.productToModel4.symm x).1 ∈
      ((chartAt (Model 3) p.1).symm ≫ₕ chartAt (Model 3) q.1).source := by
  have hn := hx
  rw [b79_inner_transition_eq d p q] at hn
  exact b79_native_angular_source d p q x hn

private theorem b79_inner_transition_germ {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) (x : Model 4)
    (hx : x ∈ ((CompletionAmbientSmoothAtlas.innerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.innerSeamChart d q).source) :
    (fun z : Model 4 => ((CompletionAmbientSmoothAtlas.innerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.innerSeamChart d q) z) =ᶠ[𝓝 x]
    (fun z : Model 4 => CompletionAmbientSmoothAtlas.productToModel4
      (chartAt (Model 3) q.1 ((chartAt (Model 3) p.1).symm
        (CompletionAmbientSmoothAtlas.productToModel4.symm z).1),
        (CompletionAmbientSmoothAtlas.productToModel4.symm z).2)) := by
  filter_upwards [((CompletionAmbientSmoothAtlas.innerSeamChart d p).symm ≫ₕ
    CompletionAmbientSmoothAtlas.innerSeamChart d q).open_source.mem_nhds hx] with z hz
  exact inner_actual_transition_formula d p q z hz

private theorem inner_actual_transition_jacobian {K : Representative} (d : ImmersedDisk K)
    (p q : UnitS3 × Completion.SeamTime d) (x : Model 4)
    (hx : x ∈ ((CompletionAmbientSmoothAtlas.innerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.innerSeamChart d q).source) :
    actualTransitionJacobian d (CompletionAmbientSmoothAtlas.innerSeamChart d p)
      (CompletionAmbientSmoothAtlas.innerSeamChart d q) x =
    angularTransitionJacobian p.1 q.1 (CompletionAmbientSmoothAtlas.productToModel4.symm x).1 := by
  have hu := b79_inner_angular_source d p q x hx
  have hf := sphere_chart_transition_differentiable p.1 q.1
    (CompletionAmbientSmoothAtlas.productToModel4.symm x).1 hu
  have hg := b79_inner_transition_germ d p q x hx
  unfold actualTransitionJacobian angularTransitionJacobian
  exact b79_jacobian_of_product_germ _ _ x hf hg

/-- At the actual outer seam point, the B79 overlap Jacobian is the
angular transition determinant, with no dependence on the signed time. -/
private theorem outer_seam_jacobian_at {K : Representative} (d : ImmersedDisk K)
    (a b s : UnitS3) (t : Completion.SeamTime d)
    (ha : s ∈ (chartAt (Model 3) a).source)
    (hb : s ∈ (chartAt (Model 3) b).source) :
    let p := (a, seamSampleTime d)
    let q := (b, seamSampleTime d)
    let x := CompletionAmbientSmoothAtlas.outerSeamChart d p (Completion.outerSeam d (s, t))
    LinearMap.det (fderiv ℝ ((CompletionAmbientSmoothAtlas.outerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.outerSeamChart d q) x).toLinearMap =
      LinearMap.det (fderiv ℝ (fun u : Model 3 =>
        chartAt (Model 3) b ((chartAt (Model 3) a).symm u))
        (chartAt (Model 3) a s)).toLinearMap := by
  let p := (a, seamSampleTime d)
  let q := (b, seamSampleTime d)
  let z := Completion.outerSeam d (s, t)
  let c := CompletionAmbientSmoothAtlas.outerSeamChart d p
  let x := c z
  have hca : z ∈ c.source := outer_sample_chart_covers_full_time d a s t ha
  have hcb : z ∈ (CompletionAmbientSmoothAtlas.outerSeamChart d q).source :=
    outer_sample_chart_covers_full_time d b s t hb
  have htransition : x ∈ (c.symm ≫ₕ CompletionAmbientSmoothAtlas.outerSeamChart d q).source := by
    refine ⟨c.map_source hca, ?_⟩
    simpa [x, c.left_inv hca] using hcb
  have hcoord : CompletionAmbientSmoothAtlas.productToModel4.symm x =
      (chartAt (Model 3) a s, (t : ℝ)) := by
    dsimp [x, c, p, z]
    rw [CompletionAmbientSmoothAtlas.outerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
    simp [OpenPartialHomeomorph.trans_apply, native_seam_chart_apply,
      OpenPartialHomeomorph.prod_apply, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_coe, chartAt_self_eq]
    rfl
  have hj := outer_actual_transition_jacobian d p q x htransition
  simpa [actualTransitionJacobian, angularTransitionJacobian, hcoord, p, q, x, c, z] using hj

/-- At the actual inner seam point, the B79 overlap Jacobian is the
angular transition determinant, with no dependence on the signed time. -/
private theorem inner_seam_jacobian_at {K : Representative} (d : ImmersedDisk K)
    (a b s : UnitS3) (t : Completion.SeamTime d)
    (ha : s ∈ (chartAt (Model 3) a).source)
    (hb : s ∈ (chartAt (Model 3) b).source) :
    let p := (a, seamSampleTime d)
    let q := (b, seamSampleTime d)
    let x := CompletionAmbientSmoothAtlas.innerSeamChart d p (Completion.innerSeam d (s, t))
    LinearMap.det (fderiv ℝ ((CompletionAmbientSmoothAtlas.innerSeamChart d p).symm ≫ₕ
      CompletionAmbientSmoothAtlas.innerSeamChart d q) x).toLinearMap =
      LinearMap.det (fderiv ℝ (fun u : Model 3 =>
        chartAt (Model 3) b ((chartAt (Model 3) a).symm u))
        (chartAt (Model 3) a s)).toLinearMap := by
  let p := (a, seamSampleTime d)
  let q := (b, seamSampleTime d)
  let z := Completion.innerSeam d (s, t)
  let c := CompletionAmbientSmoothAtlas.innerSeamChart d p
  let x := c z
  have hca : z ∈ c.source := inner_sample_chart_covers_full_time d a s t ha
  have hcb : z ∈ (CompletionAmbientSmoothAtlas.innerSeamChart d q).source :=
    inner_sample_chart_covers_full_time d b s t hb
  have htransition : x ∈ (c.symm ≫ₕ CompletionAmbientSmoothAtlas.innerSeamChart d q).source := by
    refine ⟨c.map_source hca, ?_⟩
    simpa [x, c.left_inv hca] using hcb
  have hcoord : CompletionAmbientSmoothAtlas.productToModel4.symm x =
      (chartAt (Model 3) a s, (t : ℝ)) := by
    dsimp [x, c, p, z]
    rw [CompletionAmbientSmoothAtlas.innerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
    simp [OpenPartialHomeomorph.trans_apply, native_seam_chart_apply,
      OpenPartialHomeomorph.prod_apply, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_coe, chartAt_self_eq]
    rfl
  have hj := inner_actual_transition_jacobian d p q x htransition
  simpa [actualTransitionJacobian, angularTransitionJacobian, hcoord, p, q, x, c, z] using hj

/-- Given the actual weighted inverse-transition Jacobian, its chosen sign
transports every original positive determinant to the completion chart. -/
private theorem weighted_inverse_jacobian_transports_positive
    (σ c j t : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hsign : 0 < σ * (c * j)) (hframe : 0 < c * (j * t)) : 0 < σ * t := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hsign ⊢
    rw [← mul_assoc] at hframe
    exact (mul_pos_iff_of_pos_left hsign).mp hframe
  · simp only [neg_one_mul] at hsign ⊢
    have h : 0 < (-(c * j)) * (-t) := by
      rw [neg_mul_neg, mul_assoc]
      exact hframe
    exact (mul_pos_iff_of_pos_left hsign).mp h

/-- The original compact collar coordinate `r = -t` contributes one and
only one negative time direction. -/
private theorem collar_time_flip_jacobian (u : Model 3) (t : ℝ) :
    LinearMap.det (fderiv ℝ (fun p : Model 3 × ℝ => (p.1, -p.2)) (u, t)).toLinearMap = -1 := by
  have hderiv : fderiv ℝ (fun p : Model 3 × ℝ => (p.1, -p.2)) (u, t) =
      (ContinuousLinearMap.id ℝ (Model 3)).prodMap (-(ContinuousLinearMap.id ℝ ℝ)) := by
    have hfun : Prod.map (id : Model 3 → Model 3) (-(id : ℝ → ℝ)) =
        (fun z : Model 3 × ℝ => (z.1, -z.2)) := by
      funext z
      cases z
      rfl
    rw [← hfun]
    exact (HasFDerivAt.prodMap (u, t) (hasFDerivAt_id u) (hasFDerivAt_id t).neg).fderiv
  rw [hderiv]
  change LinearMap.det ((LinearMap.id : Model 3 →ₗ[ℝ] Model 3).prodMap
    (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ))) = -1
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  rw [← neg_one_smul ℝ (LinearMap.id : ℝ →ₗ[ℝ] ℝ)]
  simp [LinearMap.det_smul]

/-- The B79 core and two original seam chart families, reconstructed with
exactly the same public chart definitions; no new atlas is selected. -/
private abbrev AmbientChartIndex {K : Representative} (d : ImmersedDisk K) :=
  InteriorCarrier 4 (GlobalBlowup d) ⊕
    ((UnitS3 × Completion.SeamTime d) ⊕ (UnitS3 × Completion.SeamTime d))

private def ambientIndexedChart {K : Representative} (d : ImmersedDisk K) :
    AmbientChartIndex d → OpenPartialHomeomorph (Completion.Ambient d) (Model 4)
  | .inl p => CompletionAmbientSmoothAtlas.coreInteriorChart d p
  | .inr (.inl p) => CompletionAmbientSmoothAtlas.outerSeamChart d p
  | .inr (.inr p) => CompletionAmbientSmoothAtlas.innerSeamChart d p

private theorem ambient_core_chart_source {K : Representative} (d : ImmersedDisk K)
    (p : InteriorCarrier 4 (GlobalBlowup d)) :
    CompletionAmbientSmoothAtlas.ambientInteriorMap d p ∈
      (CompletionAmbientSmoothAtlas.coreInteriorChart d p).source := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  rw [CompletionAmbientSmoothAtlas.coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨p, mem_chart_source (Model 4) p, rfl⟩

private theorem ambient_outer_chart_source {K : Representative} (d : ImmersedDisk K)
    (p : UnitS3 × Completion.SeamTime d) :
    Completion.outerSeam d p ∈ (CompletionAmbientSmoothAtlas.outerSeamChart d p).source := by
  rw [CompletionAmbientSmoothAtlas.outerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨p, ?_, rfl⟩
  simp [OpenPartialHomeomorph.trans_source, mem_chart_source]

private theorem ambient_inner_chart_source {K : Representative} (d : ImmersedDisk K)
    (p : UnitS3 × Completion.SeamTime d) :
    Completion.innerSeam d p ∈ (CompletionAmbientSmoothAtlas.innerSeamChart d p).source := by
  rw [CompletionAmbientSmoothAtlas.innerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨p, ?_, rfl⟩
  simp [OpenPartialHomeomorph.trans_source, mem_chart_source]

/-- Actual B79 chart-family cover, including both ends and every seam point. -/
private theorem ambient_actual_chart_cover {K : Representative} (d : ImmersedDisk K)
    (q : Completion.Ambient d) :
    ∃ i : AmbientChartIndex d, q ∈ (ambientIndexedChart d i).source := by
  rcases (completion_chart_cover d).1 q with h | h | h
  · obtain ⟨p, hp, rfl⟩ := h
    let p' : InteriorCarrier 4 (GlobalBlowup d) :=
      ⟨p, ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint p).mpr hp⟩
    exact ⟨.inl p', ambient_core_chart_source d p'⟩
  · obtain ⟨p, rfl⟩ := h
    exact ⟨.inr (.inl p), ambient_outer_chart_source d p⟩
  · obtain ⟨p, rfl⟩ := h
    exact ⟨.inr (.inr p), ambient_inner_chart_source d p⟩

/-- Given an actual open cover, B73 topology and the chosen B79 manifold
supply its subordinate smooth partition. The positive cover itself remains N2. -/
private theorem actual_subordinate_partition {K : Representative} (d : ImmersedDisk K)
    {ι : Type*} (U : ι → Set (Completion.Ambient d))
    (ho : ∀ i, IsOpen (U i)) (hU : Set.univ ⊆ ⋃ i, U i) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ∃ f : SmoothPartitionOfUnity ι (𝓡 4) (Completion.Ambient d) Set.univ,
      f.IsSubordinate U := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  letI : T2Space (Completion.Ambient d) := (CompletionAttachTopology.completed_original_spaces d).1
  letI : SecondCountableTopology (Completion.Ambient d) := (CompletionAttachTopology.completed_original_spaces d).2.1
  letI : LocallyCompactSpace (Completion.Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient d)
  letI : SigmaCompactSpace (Completion.Ambient d) := sigmaCompactSpace_of_locallyCompact_secondCountable
  exact SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ U ho hU

/-- A partition subordinate to the real three-family chart cover. This
partition is not yet subordinate to a compatible positive refinement. -/
private theorem ambient_chart_partition {K : Representative} (d : ImmersedDisk K) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ∃ f : SmoothPartitionOfUnity (AmbientChartIndex d) (𝓡 4)
        (Completion.Ambient d) Set.univ,
      f.IsSubordinate (fun i => (ambientIndexedChart d i).source) := by
  apply actual_subordinate_partition d
  · intro i
    exact (ambientIndexedChart d i).open_source
  · intro q _
    obtain ⟨i, hi⟩ := ambient_actual_chart_cover d q
    exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- Candidate fiberwise glued form for a supplied chart refinement and
weights. The existence of compatible signs, support, smoothness and nonzero
are separate obligations and are not assumed to be solved here. -/
private def dependentChartFinsum {K : Representative} (d : ImmersedDisk K)
    {ι : Type*} (U : ι → Set (Completion.Ambient d))
    (chart : ι → OpenPartialHomeomorph (Completion.Ambient d) (Model 4))
    (c : ι → ℝ) (ρ : ι → Completion.Ambient d → ℝ)
    (p : Completion.Ambient d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ContinuousAlternatingMap ℝ (TangentSpace (𝓡 4) p) ℝ (Fin 4) := by
  classical
  letI := (CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d).charts
  exact ∑ᶠ i, ρ i p • (if p ∈ U i then completionChartForm d (c i) (chart i) p else 0)

/-- Pointwise positive-ray weighted sum: this is the scalar inequality needed
for the glued form, conditional only on the actual partition properties and
finite support. Supplying these properties fiberwise remains an N5 obligation. -/
private theorem positive_weighted_finsum {ι : Type*} (ρ α : ι → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hsum : (∑ᶠ i, ρ i) = 1)
    (hα : ∀ i, 0 < ρ i → 0 < α i)
    (hf : HasFiniteSupport (fun i => ρ i * α i)) :
    0 < ∑ᶠ i, ρ i * α i := by
  have hex : ∃ i, 0 < ρ i := by
    by_contra h
    have hz : ρ = 0 := by
      funext i
      have hi : ¬ 0 < ρ i := by
        intro hi
        exact h ⟨i, hi⟩
      exact le_antisymm (le_of_not_gt hi) (hρ i)
    rw [hz] at hsum
    simp at hsum
  apply finsum_pos
  · intro i
    by_cases hp : 0 < ρ i
    · exact le_of_lt (mul_pos hp (hα i hp))
    · have hz : ρ i = 0 := le_antisymm (le_of_not_gt hp) (hρ i)
      simp [hz]
  · obtain ⟨i, hi⟩ := hex
    exact ⟨i, mul_pos hi (hα i hi)⟩
  · exact hf

run_cmd do let e ← IO.getStderr; e.putStrLn "B94A:N1_N3_PARTIAL:NOT_PASS"; e.flush

/-- Qualified B97 supplies injectivity of the actual core differential at
every core point, including both original boundary components. -/
private theorem actual_core_derivative_injective {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  have h := CompletionNativeImmersions.ambientCore_immersion d
  exact h.mfderiv_injective (by simp) p

/-- The two genuine tangent spaces have the same model dimension; B97
therefore makes the core derivative bijective even at the boundary. -/
private theorem actual_core_derivative_bijective {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    Function.Bijective (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  dsimp only
  have hinj := actual_core_derivative_injective d p
  have hdim : Module.finrank ℝ (TangentSpace (𝓡∂ 4) p) =
      Module.finrank ℝ (TangentSpace (𝓡 4) (Completion.ambientCore d p)) := by rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- The actual inverse tangent transport is determined by the B97 core
map; it is not an added assumption or a change to the original charts. -/
private def actual_core_tangent_equiv {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    TangentSpace (𝓡∂ 4) p ≃ₗ[ℝ] TangentSpace (𝓡 4) (Completion.ambientCore d p) := by
  letI := (CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d).charts
  exact LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p).toLinearMap
    (actual_core_derivative_bijective d p)

private theorem actual_core_tangent_equiv_apply {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ∀ v : TangentSpace (𝓡∂ 4) p,
      actual_core_tangent_equiv d p v =
        mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p v := by
  dsimp only
  intro v
  rfl

/-- The original signed chart form transported to the actual completion
fiber via the inverse B97 derivative. -/
private def pushedCoreChartForm {K : Representative} (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (p : GlobalBlowup d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ContinuousAlternatingMap ℝ (TangentSpace (𝓡 4) (Completion.ambientCore d p)) ℝ (Fin 4) := by
  letI := (CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d).charts
  exact (coreChartForm d a p).compContinuousLinearMap
    ((actual_core_tangent_equiv d p).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The transported form evaluates on every actual pushed core frame exactly
as the original form, including the original boundary. -/
private theorem pushedCoreChartForm_on_core {K : Representative} (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (p : GlobalBlowup d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ∀ v : Fin 4 → TangentSpace (𝓡∂ 4) p,
      pushedCoreChartForm d a p
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) =
          coreChartForm d a p v := by
  letI := (CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d).charts
  intro v
  simp [pushedCoreChartForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ← actual_core_tangent_equiv_apply, Function.comp_def]

/-- Every original positive frame has an actual positive transported chart
form on its completion fiber. This uses the same positive-frame witness. -/
private theorem positive_frame_has_pushed_form {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) (v : Fin 4 → TangentSpace (𝓡∂ 4) p)
    (hp : Completion.PositiveAmbientFrame d p v) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ∃ a : GlobalBlowupPieces d, p ∈ (globalPieceChart d a).source ∧
      0 < pushedCoreChartForm d a p
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) := by
  obtain ⟨a, ha, hv⟩ := positive_frame_has_positive_coreChartForm d p v hp
  exact ⟨a, ha, by simpa only [pushedCoreChartForm_on_core] using hv⟩

/-- Any original positive frame has nonzero determinant in any actual
maximal completion chart containing its image. This gives the sample sign
from actual data, including at a boundary point. -/
private theorem transported_positive_frame_chart_det_ne_zero {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) p) (hv : Completion.PositiveAmbientFrame d p v)
    (chart : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    chart ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ chart.source →
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
        (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i))) ≠ 0 := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro hm hp
  have hm1 : chart ∈ IsManifold.maximalAtlas (𝓡 4) 1 (Completion.Ambient d) :=
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓡 4) (by simp)) hm
  have hchart := isInvertible_mfderiv_extend hm1 hp
  let T := mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p
  let L := mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
  have hL : Function.Injective L := by
    intro x y hxy
    let E := NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (chart.extend (𝓡 4) (Completion.ambientCore d p))
    let D := mfderiv (𝓡 4) 𝓘(ℝ, Model 4)
      (chart.extend (𝓡 4)) (Completion.ambientCore d p)
    have hxy' : E.toContinuousLinearMap (D x) = E.toContinuousLinearMap (D y) := by
      change E.toContinuousLinearMap (D x) = E.toContinuousLinearMap (D y) at hxy
      exact hxy
    have hEinj : Function.Injective E.toContinuousLinearMap := by
      intro u w huw
      apply E.injective
      change E.toContinuousLinearMap u = E.toContinuousLinearMap w
      exact huw
    apply hchart.injective
    exact hEinj hxy'
  have hfirst : LinearIndependent ℝ (T ∘ v) :=
    (original_positive_frame_independent d p v hv).map' T.toLinearMap
      (LinearMap.ker_eq_bot.mpr (actual_core_derivative_injective d p))
  have hsecond : LinearIndependent ℝ (L ∘ (T ∘ v)) :=
    hfirst.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hL)
  have hcoords : LinearIndependent ℝ (fun i => L (T (v i))) := by
    simpa [Function.comp_def] using hsecond
  have hspan : Submodule.span ℝ (Set.range (fun i => L (T (v i)))) = ⊤ :=
    hcoords.span_eq_top_of_card_eq_finrank' (by simp [finrank_euclideanSpace_fin])
  have hunit := ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.is_basis_iff_det).mp ⟨hcoords, hspan⟩
  exact hunit.ne_zero

/-- A positive frame is selected from its actual construction, not supplied as
an external orientation assumption. -/
private def selectedOriginalPositiveFrame {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) : Fin 4 → TangentSpace (𝓡∂ 4) p :=
  Classical.choose (original_positive_frame_exists d p)

private theorem selectedOriginalPositiveFrame_positive {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) : Completion.PositiveAmbientFrame d p (selectedOriginalPositiveFrame d p) :=
  Classical.choose_spec (original_positive_frame_exists d p)

/-- The sign chosen at an actual core point for an actual completion chart.
This depends only on the original positive frame and the actual derivatives. -/
private def referenceChartSign {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) (chart : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) : ℝ := by
  letI := (CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d).charts
  exact coefficientSign ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
    (fun i => mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
      (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (selectedOriginalPositiveFrame d p i))))

/-- The selected actual sign makes the actual pushed original positive
sample frame positive, with no additional orientation assumption. -/
private theorem referenceChartSign_positive {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) (chart : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    chart ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ chart.source →
    0 < referenceChartSign d p chart *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
          (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (selectedOriginalPositiveFrame d p i))) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro hm hp
  have hn := transported_positive_frame_chart_det_ne_zero d p (selectedOriginalPositiveFrame d p)
    (selectedOriginalPositiveFrame_positive d p) chart hm hp
  change 0 < coefficientSign _ * _
  exact (coefficient_sign_positive_iff _ _ hn).2 (mul_self_pos.mpr hn)

/-- Actual sign selected at the original negative-time core sample for each
outer seam angular centre. -/
private def outerSampleSign {K : Representative} (d : ImmersedDisk K) (s : UnitS3) : ℝ :=
  referenceChartSign d (outerSampleCore d s).val
    (CompletionAmbientSmoothAtlas.outerSeamChart d (s, seamSampleTime d))

/-- The corresponding actual inner seam sign. -/
private def innerSampleSign {K : Representative} (d : ImmersedDisk K) (s : UnitS3) : ℝ :=
  referenceChartSign d (innerSampleCore d s).val
    (CompletionAmbientSmoothAtlas.innerSeamChart d (s, seamSampleTime d))

private theorem outer_sample_sign_positive {K : Representative} (d : ImmersedDisk K) (s : UnitS3) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (outerSampleCore d s).val
    let chart := CompletionAmbientSmoothAtlas.outerSeamChart d (s, seamSampleTime d)
    0 < outerSampleSign d s *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
          (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (selectedOriginalPositiveFrame d p i))) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  have hsource := outer_sample_chart_covers_full_time d s s (seamSampleTime d) (mem_chart_source _ _)
  rw [← outer_sample_identification d s] at hsource
  exact referenceChartSign_positive d (outerSampleCore d s).val
    (CompletionAmbientSmoothAtlas.outerSeamChart d (s, seamSampleTime d))
    (A.outer_charts (s, seamSampleTime d)) hsource

private theorem inner_sample_sign_positive {K : Representative} (d : ImmersedDisk K) (s : UnitS3) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (innerSampleCore d s).val
    let chart := CompletionAmbientSmoothAtlas.innerSeamChart d (s, seamSampleTime d)
    0 < innerSampleSign d s *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
          (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (selectedOriginalPositiveFrame d p i))) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  have hsource := inner_sample_chart_covers_full_time d s s (seamSampleTime d) (mem_chart_source _ _)
  rw [← inner_sample_identification d s] at hsource
  exact referenceChartSign_positive d (innerSampleCore d s).val
    (CompletionAmbientSmoothAtlas.innerSeamChart d (s, seamSampleTime d))
    (A.inner_charts (s, seamSampleTime d)) hsource

/-- Every original positive frame is positive under every original chart form
whose source contains the point. -/
private theorem coreChartForm_positive_every_original_frame {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) p) (hv : Completion.PositiveAmbientFrame d p v)
    (a : GlobalBlowupPieces d) (ha : p ∈ (globalPieceChart d a).source) :
    0 < coreChartForm d a p v := by
  have h := positive_frame_in_every_original_chart d p v hv a ha
  have hc : globalOrientationCoefficient d a (((globalPieceChart d a).extend (𝓡∂ 4)) p) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact (lt_irrefl (0 : ℝ)) h
  rw [coreChartForm_apply]
  exact (coefficient_sign_positive_iff _ _ hc).2 h

/-- This positivity holds after the actual core differential for every
original positive frame, including boundary frames. -/
private theorem pushedCoreChartForm_positive_every_original_frame {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) p) (hv : Completion.PositiveAmbientFrame d p v)
    (a : GlobalBlowupPieces d) (ha : p ∈ (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    0 < pushedCoreChartForm d a p
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) := by
  dsimp only
  rw [pushedCoreChartForm_on_core]
  exact coreChartForm_positive_every_original_frame d p v hv a ha

private theorem coefficientSign_idempotent (c : ℝ) :
    coefficientSign (coefficientSign c) = coefficientSign c := by
  by_cases h : 0 < c <;> simp [coefficientSign, h]

/-- The actual outer sample signed completion chart form evaluates
positively on the actual original positive sample frame. -/
private theorem outer_sample_chart_form_positive {K : Representative} (d : ImmersedDisk K) (s : UnitS3) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (outerSampleCore d s).val
    0 < completionChartForm d (outerSampleSign d s)
      (CompletionAmbientSmoothAtlas.outerSeamChart d (s, seamSampleTime d)) (Completion.ambientCore d p)
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (selectedOriginalPositiveFrame d p i)) := by
  dsimp only
  rw [completionChartForm_apply]
  change 0 < coefficientSign (coefficientSign _) * _
  rw [coefficientSign_idempotent]
  exact outer_sample_sign_positive d s

/-- The actual inner sample signed completion chart form evaluates
positively on the actual original positive sample frame. -/
private theorem inner_sample_chart_form_positive {K : Representative} (d : ImmersedDisk K) (s : UnitS3) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (innerSampleCore d s).val
    0 < completionChartForm d (innerSampleSign d s)
      (CompletionAmbientSmoothAtlas.innerSeamChart d (s, seamSampleTime d)) (Completion.ambientCore d p)
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (selectedOriginalPositiveFrame d p i)) := by
  dsimp only
  rw [completionChartForm_apply]
  change 0 < coefficientSign (coefficientSign _) * _
  rw [coefficientSign_idempotent]
  exact inner_sample_sign_positive d s

private theorem topForms_positive_proportional
    (α β : ContinuousAlternatingMap ℝ (Model 4) ℝ (Fin 4)) (v : Fin 4 → (Model 4))
    (hα : 0 < α v) (hβ : 0 < β v) :
    ∃ c : ℝ, 0 < c ∧ α = c • β := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hαw (w : Fin 4 → (Model 4)) : α w = α b * b.det w := by
    have h := congrArg (fun g : AlternatingMap ℝ (Model 4) ℝ (Fin 4) => g w)
      (α.toAlternatingMap.eq_smul_basis_det b)
    change α w = α b * b.det w at h
    exact h
  have hβw (w : Fin 4 → (Model 4)) : β w = β b * b.det w := by
    have h := congrArg (fun g : AlternatingMap ℝ (Model 4) ℝ (Fin 4) => g w)
      (β.toAlternatingMap.eq_smul_basis_det b)
    change β w = β b * b.det w at h
    exact h
  refine ⟨α v / β v, div_pos hα hβ, ?_⟩
  ext w
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [hαw w, hβw w, hαw v, hβw v]
  have hb : β b * b.det v ≠ 0 := by simpa [hβw v] using ne_of_gt hβ
  have hb0 : β b ≠ 0 := (mul_ne_zero_iff.mp hb).1
  have hv0 : b.det v ≠ 0 := (mul_ne_zero_iff.mp hb).2
  field_simp [hb0, hv0] <;> ring

/-- Any two actual original chart forms at the same core point determine
the same positive ray after the actual core tangent transport. -/
private theorem pushedCoreChartForms_same_ray {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) (a b : GlobalBlowupPieces d)
    (ha : p ∈ (globalPieceChart d a).source) (hb : p ∈ (globalPieceChart d b).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∃ k : ℝ, 0 < k ∧ pushedCoreChartForm d a p = k • pushedCoreChartForm d b p := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let v := selectedOriginalPositiveFrame d p
  have hp := selectedOriginalPositiveFrame_positive d p
  have ha' := pushedCoreChartForm_positive_every_original_frame d p v hp a ha
  have hb' := pushedCoreChartForm_positive_every_original_frame d p v hp b hb
  exact topForms_positive_proportional _ _ _ ha' hb'

/-- The literal original-coordinate to outer seam-chart transition used to
transport the original orientation. The half-space range is retained for
within derivatives at the original boundary. -/
private def outerCoreToSeamCoordinates {K : Representative} (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (s : UnitS3) : Model 4 → Model 4 :=
  ((CompletionAmbientSmoothAtlas.outerSeamChart d (s, seamSampleTime d)).extend (𝓡 4)) ∘
    Completion.ambientCore d ∘ ((globalPieceChart d a).extend (𝓡∂ 4)).symm

/-- Literal inner counterpart, using the same original coordinate and width. -/
private def innerCoreToSeamCoordinates {K : Representative} (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (s : UnitS3) : Model 4 → Model 4 :=
  ((CompletionAmbientSmoothAtlas.innerSeamChart d (s, seamSampleTime d)).extend (𝓡 4)) ∘
    Completion.ambientCore d ∘ ((globalPieceChart d a).extend (𝓡∂ 4)).symm

/- Original negative signed seam, with the same collar maps and width as
B79; this section develops the actual coefficient, not a supplier premise. -/
section NegativeSeamTransport
variable {K : Representative} (d : ImmersedDisk K)

private abbrev NegativeSeam := {a : UnitS3 × Completion.SeamTime d // (a.2 : ℝ) < 0}

/-- The strict-negative locus is open in the actual whole signed seam. -/
private def negativeSeamOpen : TopologicalSpace.Opens (UnitS3 × Completion.SeamTime d) :=
  ⟨{a | (a.2 : ℝ) < 0},
    (isOpen_Iio : IsOpen (Iio (0 : ℝ))).preimage
      (continuous_subtype_val.comp continuous_snd)⟩

private local instance negativeSeam_chartedSpace :
    ChartedSpace (ModelProd (Model 3) ℝ) (NegativeSeam d) :=
  inferInstanceAs (ChartedSpace (ModelProd (Model 3) ℝ) (negativeSeamOpen d))

private local instance negativeSeam_manifold :
    IsManifold Completion.ambientEndModel ∞ (NegativeSeam d) :=
  inferInstanceAs (IsManifold Completion.ambientEndModel ∞ (negativeSeamOpen d))
private def negativeCollarMap (a : NegativeSeam d) :
    UnitS3 × CollarTime (globalCollarWidth d) :=
  (a.val.1, Completion.compactSeamTime d a.val.2 (le_of_lt a.property))

/-- Original width and signed time are retained in this smooth collar map. -/
private theorem negativeCollarMap_smooth :
    ContMDiff Completion.ambientEndModel sphereCollarModel ∞ (negativeCollarMap d) := by
  have hsub : ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞
      (fun a : NegativeSeam d => a.val) := by
    exact contMDiff_subtype_val (U := negativeSeamOpen d)
  have hs : ContMDiff Completion.ambientEndModel (𝓡 3) ∞
      (fun a : NegativeSeam d => a.val.1) := hsub.fst
  have hv : ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
      (fun a : NegativeSeam d => -(a.val.2 : ℝ)) := by
    have htime : ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
        (fun a : NegativeSeam d => (a.val.2 : ℝ)) :=
      (contMDiff_subtype_val (U := Completion.seamTimeOpen d)).comp hsub.snd
    exact htime.neg
  have ht : ContMDiff Completion.ambientEndModel (𝓡∂ 1) ∞
      (fun a : NegativeSeam d => Completion.compactSeamTime d a.val.2 (le_of_lt a.property)) := by
    rw [ContMDiff.iff_comp_isImmersionOfComplement
      (collarTime_value_isImmersionOfComplement (globalCollarWidth d))]
    constructor
    · apply continuous_induced_rng.mpr
      exact ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).neg)
    · exact hv
  exact hs.prodMk ht

private def outerNegativeCore (a : NegativeSeam d) : InteriorCarrier 4 (GlobalBlowup d) :=
  ⟨globalOuterCollar d (a.val.1, Completion.compactSeamTime d a.val.2 (le_of_lt a.property)), by
    apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    rw [globalOuterCollar_boundary_iff_zero]
    change -(a.val.2 : ℝ) ≠ 0
    exact neg_ne_zero.mpr (ne_of_lt a.property)⟩

private def innerNegativeCore (a : NegativeSeam d) : InteriorCarrier 4 (GlobalBlowup d) :=
  ⟨globalInnerCollar d (a.val.1, Completion.compactSeamTime d a.val.2 (le_of_lt a.property)), by
    apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    rw [globalInnerCollar_boundary_iff_zero]
    change -(a.val.2 : ℝ) ≠ 0
    exact neg_ne_zero.mpr (ne_of_lt a.property)⟩

private theorem outer_negative_core_val_smooth :
    ContMDiff Completion.ambientEndModel (𝓡∂ 4) ∞
      (fun a : NegativeSeam d => (outerNegativeCore d a : GlobalBlowup d)) := by
  exact (globalOuterCollar_smooth d).comp (negativeCollarMap_smooth d)

private theorem inner_negative_core_val_smooth :
    ContMDiff Completion.ambientEndModel (𝓡∂ 4) ∞
      (fun a : NegativeSeam d => (innerNegativeCore d a : GlobalBlowup d)) := by
  exact (globalInnerCollar_smooth d).comp (negativeCollarMap_smooth d)
private theorem outer_negative_identification (a : NegativeSeam d) :
    CompletionAmbientSmoothAtlas.ambientInteriorMap d (outerNegativeCore d a) = Completion.outerSeam d a.val := by
  simp [CompletionAmbientSmoothAtlas.ambientInteriorMap, outerNegativeCore, Completion.outerSeam, le_of_lt a.property]

private theorem inner_negative_identification (a : NegativeSeam d) :
    CompletionAmbientSmoothAtlas.ambientInteriorMap d (innerNegativeCore d a) = Completion.innerSeam d a.val := by
  simp [CompletionAmbientSmoothAtlas.ambientInteriorMap, innerNegativeCore, Completion.innerSeam, le_of_lt a.property]
/-- The actual open negative-seam inclusion has injective tangent derivative.
    The local inverse is the open-subtype partial homeomorphism. -/
private theorem negativeSeam_subtype_mfderiv_injective (a : NegativeSeam d) :
    Function.Injective (mfderiv Completion.ambientEndModel Completion.ambientEndModel
      (Subtype.val : NegativeSeam d → UnitS3 × Completion.SeamTime d) a) := by
  let U := negativeSeamOpen d
  let e : OpenPartialHomeomorph (NegativeSeam d) (UnitS3 × Completion.SeamTime d) :=
    U.openPartialHomeomorphSubtypeCoe ⟨a⟩
  have hsource : ∀ w : NegativeSeam d, w ∈ e.source := by
    intro w
    simp only [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]
    exact Set.mem_univ w
  have hrestrict : (fun w : NegativeSeam d => e.symm (w : UnitS3 × Completion.SeamTime d)) =
      (fun w : NegativeSeam d => w) := by
    funext w
    change e.symm (e w) = w
    exact e.left_inv (hsource w)
  have hinverse : ∀ w : NegativeSeam d,
      ContMDiffAt Completion.ambientEndModel Completion.ambientEndModel ∞
        e.symm (w : UnitS3 × Completion.SeamTime d) := by
    intro w
    apply (contMDiffAt_subtype_iff (I := Completion.ambientEndModel)
      (I' := Completion.ambientEndModel) (n := ∞) (U := U) (f := e.symm) (x := w)).mp
    change ContMDiffAt Completion.ambientEndModel Completion.ambientEndModel ∞
      (fun w : NegativeSeam d => e.symm (w : UnitS3 × Completion.SeamTime d)) w
    rw [hrestrict]
    exact contMDiffAt_id
  have he : e.MDifferentiable Completion.ambientEndModel Completion.ambientEndModel := by
    constructor
    · intro w hw
      change MDifferentiableWithinAt Completion.ambientEndModel Completion.ambientEndModel
        (Subtype.val : NegativeSeam d → UnitS3 × Completion.SeamTime d) e.source w
      exact ((contMDiff_subtype_val (I := Completion.ambientEndModel) (n := ∞)
        (U := U)).contMDiffAt.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    · intro x hx
      have hxU : x ∈ (U : Set (UnitS3 × Completion.SeamTime d)) := by
        simpa only [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using! hx
      exact ((hinverse ⟨x, hxU⟩).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  change Function.Injective (mfderiv Completion.ambientEndModel Completion.ambientEndModel e a)
  exact he.mfderiv_injective (hsource a)

/-- On actual negative seam, the outer core parameterization has
injective differential: actual seam local diffeomorphism and open subtype
inclusion provide the injective composite, and B79 gives the chain identity. -/
private theorem outer_negative_core_mfderiv_injective (a : NegativeSeam d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    Function.Injective (mfderiv Completion.ambientEndModel (𝓡∂ 4)
      (fun x : NegativeSeam d => (outerNegativeCore d x : GlobalBlowup d)) a) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  have hseam : Function.Injective (mfderiv Completion.ambientEndModel (𝓡 4)
      (Completion.outerSeam d) a.val) :=
    (A.outer_seam.isInvertible_mfderiv (by simp) a.val).injective
  have hsub := negativeSeam_subtype_mfderiv_injective d a
  have hsubmd : MDifferentiableAt Completion.ambientEndModel Completion.ambientEndModel
      (Subtype.val : NegativeSeam d → UnitS3 × Completion.SeamTime d) a :=
    (contMDiff_subtype_val (I := Completion.ambientEndModel) (n := ∞)
      (U := negativeSeamOpen d)).contMDiffAt.mdifferentiableAt (by simp)
  have hleft : Function.Injective (mfderiv Completion.ambientEndModel (𝓡 4)
      (fun x : NegativeSeam d => Completion.outerSeam d x.val) a) := by
    have hchain := mfderiv_comp a ((A.outer_seam a.val).mdifferentiableAt (by simp)) hsubmd
    change mfderiv Completion.ambientEndModel (𝓡 4)
      (fun x : NegativeSeam d => Completion.outerSeam d x.val) a = _ at hchain
    rw [hchain]
    exact hseam.comp hsub
  have heq : (fun x : NegativeSeam d => Completion.outerSeam d x.val) =
      (Completion.ambientCore d ∘ fun x : NegativeSeam d => (outerNegativeCore d x : GlobalBlowup d)) := by
    funext x
    simpa [CompletionAmbientSmoothAtlas.ambientInteriorMap] using (outer_negative_identification d x).symm
  have hchain : mfderiv Completion.ambientEndModel (𝓡 4)
      (fun x : NegativeSeam d => Completion.outerSeam d x.val) a =
      (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (outerNegativeCore d a)).comp
        (mfderiv Completion.ambientEndModel (𝓡∂ 4)
          (fun x : NegativeSeam d => (outerNegativeCore d x : GlobalBlowup d)) a) := by
    rw [heq]
    apply mfderiv_comp
    · exact A.core_smooth.contMDiffAt.mdifferentiableAt (by simp)
    · exact (outer_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)
  intro u v huv
  apply hleft
  rw [hchain]
  exact congrArg (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (outerNegativeCore d a)) huv

/-- On actual negative seam, the inner core parameterization has
injective differential: actual seam local diffeomorphism and open subtype
inclusion provide the injective composite, and B79 gives the chain identity. -/
private theorem inner_negative_core_mfderiv_injective (a : NegativeSeam d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    Function.Injective (mfderiv Completion.ambientEndModel (𝓡∂ 4)
      (fun x : NegativeSeam d => (innerNegativeCore d x : GlobalBlowup d)) a) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  have hseam : Function.Injective (mfderiv Completion.ambientEndModel (𝓡 4)
      (Completion.innerSeam d) a.val) :=
    (A.inner_seam.isInvertible_mfderiv (by simp) a.val).injective
  have hsub := negativeSeam_subtype_mfderiv_injective d a
  have hsubmd : MDifferentiableAt Completion.ambientEndModel Completion.ambientEndModel
      (Subtype.val : NegativeSeam d → UnitS3 × Completion.SeamTime d) a :=
    (contMDiff_subtype_val (I := Completion.ambientEndModel) (n := ∞)
      (U := negativeSeamOpen d)).contMDiffAt.mdifferentiableAt (by simp)
  have hleft : Function.Injective (mfderiv Completion.ambientEndModel (𝓡 4)
      (fun x : NegativeSeam d => Completion.innerSeam d x.val) a) := by
    have hchain := mfderiv_comp a ((A.inner_seam a.val).mdifferentiableAt (by simp)) hsubmd
    change mfderiv Completion.ambientEndModel (𝓡 4)
      (fun x : NegativeSeam d => Completion.innerSeam d x.val) a = _ at hchain
    rw [hchain]
    exact hseam.comp hsub
  have heq : (fun x : NegativeSeam d => Completion.innerSeam d x.val) =
      (Completion.ambientCore d ∘ fun x : NegativeSeam d => (innerNegativeCore d x : GlobalBlowup d)) := by
    funext x
    simpa [CompletionAmbientSmoothAtlas.ambientInteriorMap] using (inner_negative_identification d x).symm
  have hchain : mfderiv Completion.ambientEndModel (𝓡 4)
      (fun x : NegativeSeam d => Completion.innerSeam d x.val) a =
      (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (innerNegativeCore d a)).comp
        (mfderiv Completion.ambientEndModel (𝓡∂ 4)
          (fun x : NegativeSeam d => (innerNegativeCore d x : GlobalBlowup d)) a) := by
    rw [heq]
    apply mfderiv_comp
    · exact A.core_smooth.contMDiffAt.mdifferentiableAt (by simp)
    · exact (inner_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)
  intro u v huv
  apply hleft
  rw [hchain]
  exact congrArg (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (innerNegativeCore d a)) huv

/-- Original global chart coordinates of the actual outer negative collar. -/
private def outerNegativeCoordinates (a : GlobalBlowupPieces d) (z : NegativeSeam d) : Model 4 :=
  ((globalPieceChart d a).extend (𝓡∂ 4)) (outerNegativeCore d z)

/-- The actual original-chart derivative along the negative collar is
injective at every point where that original chart is valid. -/
private theorem outer_negative_coordinates_mvfderiv_injective
    (a : GlobalBlowupPieces d) (z : NegativeSeam d)
    (hz : (outerNegativeCore d z : GlobalBlowup d) ∈ (globalPieceChart d a).source) :
    Function.Injective (mvfderiv Completion.ambientEndModel (outerNegativeCoordinates d a) z) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  have hm : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hderiv := isInvertible_mfderiv_extend hm hz
  have hchart : Function.Injective (mvfderiv (𝓡∂ 4)
      ((globalPieceChart d a).extend (𝓡∂ 4)) (outerNegativeCore d z : GlobalBlowup d)) := by
    intro u v huv
    let p : GlobalBlowup d := outerNegativeCore d z
    let C := (globalPieceChart d a).extend (𝓡∂ 4)
    let E := NormedSpace.fromTangentSpace (𝕜 := ℝ) (C p)
    let D := mfderiv (𝓡∂ 4) 𝓘(ℝ, Model 4) C p
    have huv' : E.toContinuousLinearMap (D u) = E.toContinuousLinearMap (D v) := by
      change E.toContinuousLinearMap (D u) = E.toContinuousLinearMap (D v) at huv
      exact huv
    have hEinj : Function.Injective E.toContinuousLinearMap := by
      intro r s hrs
      apply E.injective
      change E.toContinuousLinearMap r = E.toContinuousLinearMap s
      exact hrs
    apply hderiv.injective
    exact hEinj huv'
  have hcore := outer_negative_core_mfderiv_injective d z
  have hcomp := mvfderiv_comp z ((globalPieceChart d a).mdifferentiableAt_extend hm hz)
    ((outer_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp))
  change mvfderiv Completion.ambientEndModel (outerNegativeCoordinates d a) z = _ at hcomp
  rw [hcomp]
  exact hchart.comp hcore

/-- The exact original weighted determinant on the negative seam. Its sign,
not its numerical magnitude, defines the transported product ray. -/
private def outerNegativeWeightedCoefficient (a : GlobalBlowupPieces d) (z : NegativeSeam d) : ℝ :=
  globalOrientationCoefficient d a (outerNegativeCoordinates d a z) *
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => mvfderiv Completion.ambientEndModel (outerNegativeCoordinates d a) z
        (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))

/-- Original global chart coordinates of the actual inner negative collar. -/
private def innerNegativeCoordinates (a : GlobalBlowupPieces d) (z : NegativeSeam d) : Model 4 :=
  ((globalPieceChart d a).extend (𝓡∂ 4)) (innerNegativeCore d z)

/-- The actual original-chart derivative along the negative collar is
injective at every point where that original chart is valid. -/
private theorem inner_negative_coordinates_mvfderiv_injective
    (a : GlobalBlowupPieces d) (z : NegativeSeam d)
    (hz : (innerNegativeCore d z : GlobalBlowup d) ∈ (globalPieceChart d a).source) :
    Function.Injective (mvfderiv Completion.ambientEndModel (innerNegativeCoordinates d a) z) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  have hm : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hderiv := isInvertible_mfderiv_extend hm hz
  have hchart : Function.Injective (mvfderiv (𝓡∂ 4)
      ((globalPieceChart d a).extend (𝓡∂ 4)) (innerNegativeCore d z : GlobalBlowup d)) := by
    intro u v huv
    let p : GlobalBlowup d := innerNegativeCore d z
    let C := (globalPieceChart d a).extend (𝓡∂ 4)
    let E := NormedSpace.fromTangentSpace (𝕜 := ℝ) (C p)
    let D := mfderiv (𝓡∂ 4) 𝓘(ℝ, Model 4) C p
    have huv' : E.toContinuousLinearMap (D u) = E.toContinuousLinearMap (D v) := by
      change E.toContinuousLinearMap (D u) = E.toContinuousLinearMap (D v) at huv
      exact huv
    have hEinj : Function.Injective E.toContinuousLinearMap := by
      intro r s hrs
      apply E.injective
      change E.toContinuousLinearMap r = E.toContinuousLinearMap s
      exact hrs
    apply hderiv.injective
    exact hEinj huv'
  have hcore := inner_negative_core_mfderiv_injective d z
  have hcomp := mvfderiv_comp z ((globalPieceChart d a).mdifferentiableAt_extend hm hz)
    ((inner_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp))
  change mvfderiv Completion.ambientEndModel (innerNegativeCoordinates d a) z = _ at hcomp
  rw [hcomp]
  exact hchart.comp hcore

/-- The exact original weighted determinant on the negative seam. Its sign,
not its numerical magnitude, defines the transported product ray. -/
private def innerNegativeWeightedCoefficient (a : GlobalBlowupPieces d) (z : NegativeSeam d) : ℝ :=
  globalOrientationCoefficient d a (innerNegativeCoordinates d a z) *
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => mvfderiv Completion.ambientEndModel (innerNegativeCoordinates d a) z
        (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))

/-- The actual ordered product-to-4D model basis has nonzero image
determinant under every injective derivative. -/
private theorem ambient_product_basis_det_ne_zero
    (L : (Model 3 × ℝ) →L[ℝ] Model 4) (hL : Function.Injective L) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => L (CompletionAmbientSmoothAtlas.productToModel4.symm
        (EuclideanSpace.basisFun (Fin 4) ℝ i))) ≠ 0 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let F : Model 4 →ₗ[ℝ] Model 4 := L.toLinearMap ∘ₗ
    CompletionAmbientSmoothAtlas.productToModel4.symm.toLinearMap
  have hF : Function.Injective F := hL.comp CompletionAmbientSmoothAtlas.productToModel4.symm.injective
  change b.det (F ∘ b) ≠ 0
  rw [b.det_comp, b.det_self, mul_one]
  intro hz
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at hz
  exact hz (LinearMap.ker_eq_bot.mpr hF)

/-- The original weighted orientation coefficient on the actual outer
negative seam never vanishes wherever its original chart is defined. -/
private theorem outer_negative_weighted_coefficient_ne_zero
    (a : GlobalBlowupPieces d) (z : NegativeSeam d)
    (hz : (outerNegativeCore d z : GlobalBlowup d) ∈ (globalPieceChart d a).source) :
    outerNegativeWeightedCoefficient d a z ≠ 0 := by
  have ht : outerNegativeCoordinates d a z ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target := by
    apply ((globalPieceChart d a).extend (𝓡∂ 4)).map_source
    simpa [outerNegativeCoordinates, OpenPartialHomeomorph.extend_source] using hz
  have hc := (original_atlas_applied d).2.2.1 a (outerNegativeCoordinates d a z) ht
  have hdet := ambient_product_basis_det_ne_zero
    (mvfderiv Completion.ambientEndModel (outerNegativeCoordinates d a) z)
    (outer_negative_coordinates_mvfderiv_injective d a z hz)
  exact mul_ne_zero hc hdet

/-- The original weighted orientation coefficient on the actual inner
negative seam never vanishes wherever its original chart is defined. -/
private theorem inner_negative_weighted_coefficient_ne_zero
    (a : GlobalBlowupPieces d) (z : NegativeSeam d)
    (hz : (innerNegativeCore d z : GlobalBlowup d) ∈ (globalPieceChart d a).source) :
    innerNegativeWeightedCoefficient d a z ≠ 0 := by
  have ht : innerNegativeCoordinates d a z ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target := by
    apply ((globalPieceChart d a).extend (𝓡∂ 4)).map_source
    simpa [innerNegativeCoordinates, OpenPartialHomeomorph.extend_source] using hz
  have hc := (original_atlas_applied d).2.2.1 a (innerNegativeCoordinates d a z) ht
  have hdet := ambient_product_basis_det_ne_zero
    (mvfderiv Completion.ambientEndModel (innerNegativeCoordinates d a) z)
    (inner_negative_coordinates_mvfderiv_injective d a z hz)
  exact mul_ne_zero hc hdet

/-- A smooth fixed-coordinate map has continuous determinant of its
derivative on an open domain, in the actual B79 ordered product basis. -/
private theorem ambient_product_jacobian_continuous (f : (Model 3 × ℝ) → Model 4)
    (U : Set (Model 3 × ℝ)) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (fun x =>
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => fderiv ℝ f x (CompletionAmbientSmoothAtlas.productToModel4.symm
          (EuclideanSpace.basisFun (Fin 4) ℝ i)))) U := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hc : ContinuousOn (fun x => b.toMatrix
      (fun i => fderiv ℝ f x (CompletionAmbientSmoothAtlas.productToModel4.symm
        (EuclideanSpace.basisFun (Fin 4) ℝ i)))) U := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    have hvec : ContDiffOn ℝ ∞
        (fun x : Model 3 × ℝ => fderiv ℝ f x
          (CompletionAmbientSmoothAtlas.productToModel4.symm
            (EuclideanSpace.basisFun (Fin 4) ℝ j))) U :=
      hd.clm_apply (contDiffOn_const
        (c := CompletionAmbientSmoothAtlas.productToModel4.symm
          (EuclideanSpace.basisFun (Fin 4) ℝ j)))
    have hentry : ContinuousOn (fun x : Model 3 × ℝ =>
        (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : Model 4 →L[ℝ] ℝ)
          (fderiv ℝ f x (CompletionAmbientSmoothAtlas.productToModel4.symm
            (EuclideanSpace.basisFun (Fin 4) ℝ j)))) U := by
      simpa only [Function.comp_def] using
        ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : Model 4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hvec).continuousOn
    simpa only [Basis.toMatrix_apply, Basis.coord_apply, EuclideanSpace.basisFun_repr,
      PiLp.proj_apply, OrthonormalBasis.coe_toBasis_repr_apply, b] using hentry
  have hdet : Continuous (Matrix.det : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :=
    Continuous.matrix_det continuous_id
  simpa only [Basis.det_apply, Function.comp_def] using hdet.comp_continuousOn hc

/-- Fixed negative-seam chart and original-chart overlap for the actual
outer collar, before any arbitrary sign selection. -/
private def outerNegativeFixedDomain (a : GlobalBlowupPieces d) (c : NegativeSeam d) : Set (Model 3 × ℝ) :=
  (extChartAt Completion.ambientEndModel c).target ∩
    (fun x => (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)) ⁻¹'
      (globalPieceChart d a).source

private theorem outer_negative_fixed_domain_open (a : GlobalBlowupPieces d) (c : NegativeSeam d) :
    IsOpen (outerNegativeFixedDomain d a c) := by
  have hinv : ContinuousOn (extChartAt Completion.ambientEndModel c).symm
      (extChartAt Completion.ambientEndModel c).target :=
    (contMDiffOn_extChartAt_symm (I := Completion.ambientEndModel) (n := ∞) c).continuousOn
  have hcore : ContinuousOn (fun x => (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d))
      (extChartAt Completion.ambientEndModel c).target :=
    (outer_negative_core_val_smooth d).continuous.comp_continuousOn hinv
  exact hcore.isOpen_inter_preimage (isOpen_extChartAt_target c) (globalPieceChart d a).open_source

/-- Fixed-chart original coefficient × true Jacobian; unlike the intrinsic
pointwise version, the product coordinates do not vary with x. -/
private def outerNegativeFixedWeightedCoefficient (a : GlobalBlowupPieces d) (c : NegativeSeam d)
    (x : Model 3 × ℝ) : ℝ :=
  globalOrientationCoefficient d a (outerNegativeCoordinates d a ((extChartAt Completion.ambientEndModel c).symm x)) *
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => fderiv ℝ (outerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) x
        (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))

/-- The original weighted determinant is continuous on its actual fixed
negative-seam/original-chart overlap. -/
private theorem outer_negative_fixed_weighted_continuous
    (a : GlobalBlowupPieces d) (c : NegativeSeam d) :
    ContinuousOn (outerNegativeFixedWeightedCoefficient d a c) (outerNegativeFixedDomain d a c) := by
  let U := outerNegativeFixedDomain d a c
  have hU : IsOpen U := outer_negative_fixed_domain_open d a c
  have hinv : ContMDiffOn 𝓘(ℝ, Model 3 × ℝ) Completion.ambientEndModel ∞
      (extChartAt Completion.ambientEndModel c).symm U :=
    (contMDiffOn_extChartAt_symm (I := Completion.ambientEndModel) (n := ∞) c).mono inter_subset_left
  have hcore : ContMDiffOn 𝓘(ℝ, Model 3 × ℝ) (𝓡∂ 4) ∞
      (fun x => (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)) U :=
    (outer_negative_core_val_smooth d).comp_contMDiffOn hinv
  have hm : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hcoordsM : ContMDiffOn 𝓘(ℝ, Model 3 × ℝ) 𝓘(ℝ, Model 4) ∞
      (outerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) U := by
    apply ((globalPieceChart d a).contMDiffOn_extend hm).comp hcore
    intro x hx
    exact hx.2
  have hcoords : ContDiffOn ℝ ∞
      (outerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) U := hcoordsM.contDiffOn
  have hcoeff : ContinuousOn (fun x => globalOrientationCoefficient d a
      (outerNegativeCoordinates d a ((extChartAt Completion.ambientEndModel c).symm x))) U := by
    apply ((original_atlas_applied d).2.1 a).comp hcoords.continuousOn
    intro x hx
    apply ((globalPieceChart d a).extend (𝓡∂ 4)).map_source
    simpa [outerNegativeCoordinates, OpenPartialHomeomorph.extend_source] using hx.2
  exact hcoeff.mul (ambient_product_jacobian_continuous _ U hU hcoords)

/-- Fixed negative-seam chart and original-chart overlap for the actual
inner collar, before any arbitrary sign selection. -/
private def innerNegativeFixedDomain (a : GlobalBlowupPieces d) (c : NegativeSeam d) : Set (Model 3 × ℝ) :=
  (extChartAt Completion.ambientEndModel c).target ∩
    (fun x => (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)) ⁻¹'
      (globalPieceChart d a).source

private theorem inner_negative_fixed_domain_open (a : GlobalBlowupPieces d) (c : NegativeSeam d) :
    IsOpen (innerNegativeFixedDomain d a c) := by
  have hinv : ContinuousOn (extChartAt Completion.ambientEndModel c).symm
      (extChartAt Completion.ambientEndModel c).target :=
    (contMDiffOn_extChartAt_symm (I := Completion.ambientEndModel) (n := ∞) c).continuousOn
  have hcore : ContinuousOn (fun x => (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d))
      (extChartAt Completion.ambientEndModel c).target :=
    (inner_negative_core_val_smooth d).continuous.comp_continuousOn hinv
  exact hcore.isOpen_inter_preimage (isOpen_extChartAt_target c) (globalPieceChart d a).open_source

/-- Fixed-chart original coefficient × true Jacobian; unlike the intrinsic
pointwise version, the product coordinates do not vary with x. -/
private def innerNegativeFixedWeightedCoefficient (a : GlobalBlowupPieces d) (c : NegativeSeam d)
    (x : Model 3 × ℝ) : ℝ :=
  globalOrientationCoefficient d a (innerNegativeCoordinates d a ((extChartAt Completion.ambientEndModel c).symm x)) *
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => fderiv ℝ (innerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) x
        (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))

/-- The original weighted determinant is continuous on its actual fixed
negative-seam/original-chart overlap. -/
private theorem inner_negative_fixed_weighted_continuous
    (a : GlobalBlowupPieces d) (c : NegativeSeam d) :
    ContinuousOn (innerNegativeFixedWeightedCoefficient d a c) (innerNegativeFixedDomain d a c) := by
  let U := innerNegativeFixedDomain d a c
  have hU : IsOpen U := inner_negative_fixed_domain_open d a c
  have hinv : ContMDiffOn 𝓘(ℝ, Model 3 × ℝ) Completion.ambientEndModel ∞
      (extChartAt Completion.ambientEndModel c).symm U :=
    (contMDiffOn_extChartAt_symm (I := Completion.ambientEndModel) (n := ∞) c).mono inter_subset_left
  have hcore : ContMDiffOn 𝓘(ℝ, Model 3 × ℝ) (𝓡∂ 4) ∞
      (fun x => (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)) U :=
    (inner_negative_core_val_smooth d).comp_contMDiffOn hinv
  have hm : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hcoordsM : ContMDiffOn 𝓘(ℝ, Model 3 × ℝ) 𝓘(ℝ, Model 4) ∞
      (innerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) U := by
    apply ((globalPieceChart d a).contMDiffOn_extend hm).comp hcore
    intro x hx
    exact hx.2
  have hcoords : ContDiffOn ℝ ∞
      (innerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) U := hcoordsM.contDiffOn
  have hcoeff : ContinuousOn (fun x => globalOrientationCoefficient d a
      (innerNegativeCoordinates d a ((extChartAt Completion.ambientEndModel c).symm x))) U := by
    apply ((original_atlas_applied d).2.1 a).comp hcoords.continuousOn
    intro x hx
    apply ((globalPieceChart d a).extend (𝓡∂ 4)).map_source
    simpa [innerNegativeCoordinates, OpenPartialHomeomorph.extend_source] using hx.2
  exact hcoeff.mul (ambient_product_jacobian_continuous _ U hU hcoords)

/-- The fixed-coordinate original weighted determinant on the actual
outer negative overlap is nonzero, using both chart differentials and the
actual collar differential. -/
private theorem outer_negative_fixed_weighted_ne_zero
    (a : GlobalBlowupPieces d) (c : NegativeSeam d) (x : Model 3 × ℝ)
    (hx : x ∈ outerNegativeFixedDomain d a c) : outerNegativeFixedWeightedCoefficient d a c x ≠ 0 := by
  let e := extChartAt Completion.ambientEndModel c
  have hinv0 := (isInvertible_mfderivWithin_extChartAt_symm (I := Completion.ambientEndModel) hx.1).injective
  have hinv : Function.Injective (mfderiv 𝓘(ℝ, Model 3 × ℝ) Completion.ambientEndModel e.symm x) := by
    simpa [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ, e] using hinv0
  have hmd : MDifferentiableAt 𝓘(ℝ, Model 3 × ℝ) Completion.ambientEndModel e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := Completion.ambientEndModel) (n := ∞) c x hx.1).contMDiffAt
      ((isOpen_extChartAt_target (I := Completion.ambientEndModel) c).mem_nhds hx.1)).mdifferentiableAt (by simp)
  have hp := outer_negative_coordinates_mvfderiv_injective d a (e.symm x) hx.2
  have hm : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hcoordmd : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ, Model 4)
      (outerNegativeCoordinates d a) (e.symm x) := by
    have hc := (globalPieceChart d a).mdifferentiableAt_extend hm hx.2
    have hn : MDifferentiableAt Completion.ambientEndModel (𝓡∂ 4)
        (fun z : NegativeSeam d => (outerNegativeCore d z : GlobalBlowup d)) (e.symm x) :=
      ((outer_negative_core_val_smooth d).contMDiffAt (x := e.symm x)).mdifferentiableAt (by simp)
    change MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ, Model 4)
      (((globalPieceChart d a).extend (𝓡∂ 4)) ∘
        (fun z : NegativeSeam d => (outerNegativeCore d z : GlobalBlowup d))) (e.symm x)
    exact hc.comp (e.symm x) hn
  have hcomp : Function.Injective (mvfderiv 𝓘(ℝ, Model 3 × ℝ) (outerNegativeCoordinates d a ∘ e.symm) x) := by
    rw [mvfderiv_comp x hcoordmd hmd]
    exact hp.comp hinv
  have hf : Function.Injective (fderiv ℝ (outerNegativeCoordinates d a ∘ e.symm) x) := by
    intro u v huv
    let E := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
    apply E.symm.injective
    apply hcomp
    rw [mvfderiv_eq_fderiv]
    change (fderiv ℝ (outerNegativeCoordinates d a ∘ e.symm) x) (E (E.symm u)) =
      (fderiv ℝ (outerNegativeCoordinates d a ∘ e.symm) x) (E (E.symm v))
    rw [E.apply_symm_apply, E.apply_symm_apply]
    exact huv
  have ht : outerNegativeCoordinates d a (e.symm x) ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target := by
    change ((globalPieceChart d a).extend (𝓡∂ 4)) (outerNegativeCore d (e.symm x) : GlobalBlowup d) ∈ _
    apply ((globalPieceChart d a).extend (𝓡∂ 4)).map_source
    rw [OpenPartialHomeomorph.extend_source]
    exact hx.2
  have hc := (original_atlas_applied d).2.2.1 a (outerNegativeCoordinates d a (e.symm x)) ht
  exact mul_ne_zero hc (ambient_product_basis_det_ne_zero _ hf)

/-- The fixed-coordinate original weighted determinant on the actual
inner negative overlap is nonzero, using both chart differentials and the
actual collar differential. -/
private theorem inner_negative_fixed_weighted_ne_zero
    (a : GlobalBlowupPieces d) (c : NegativeSeam d) (x : Model 3 × ℝ)
    (hx : x ∈ innerNegativeFixedDomain d a c) : innerNegativeFixedWeightedCoefficient d a c x ≠ 0 := by
  let e := extChartAt Completion.ambientEndModel c
  have hinv0 := (isInvertible_mfderivWithin_extChartAt_symm (I := Completion.ambientEndModel) hx.1).injective
  have hinv : Function.Injective (mfderiv 𝓘(ℝ, Model 3 × ℝ) Completion.ambientEndModel e.symm x) := by
    simpa [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ, e] using hinv0
  have hmd : MDifferentiableAt 𝓘(ℝ, Model 3 × ℝ) Completion.ambientEndModel e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := Completion.ambientEndModel) (n := ∞) c x hx.1).contMDiffAt
      ((isOpen_extChartAt_target (I := Completion.ambientEndModel) c).mem_nhds hx.1)).mdifferentiableAt (by simp)
  have hp := inner_negative_coordinates_mvfderiv_injective d a (e.symm x) hx.2
  have hm : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hcoordmd : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ, Model 4)
      (innerNegativeCoordinates d a) (e.symm x) := by
    have hc := (globalPieceChart d a).mdifferentiableAt_extend hm hx.2
    have hn : MDifferentiableAt Completion.ambientEndModel (𝓡∂ 4)
        (fun z : NegativeSeam d => (innerNegativeCore d z : GlobalBlowup d)) (e.symm x) :=
      ((inner_negative_core_val_smooth d).contMDiffAt (x := e.symm x)).mdifferentiableAt (by simp)
    change MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ, Model 4)
      (((globalPieceChart d a).extend (𝓡∂ 4)) ∘
        (fun z : NegativeSeam d => (innerNegativeCore d z : GlobalBlowup d))) (e.symm x)
    exact hc.comp (e.symm x) hn
  have hcomp : Function.Injective (mvfderiv 𝓘(ℝ, Model 3 × ℝ) (innerNegativeCoordinates d a ∘ e.symm) x) := by
    rw [mvfderiv_comp x hcoordmd hmd]
    exact hp.comp hinv
  have hf : Function.Injective (fderiv ℝ (innerNegativeCoordinates d a ∘ e.symm) x) := by
    intro u v huv
    let E := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
    apply E.symm.injective
    apply hcomp
    rw [mvfderiv_eq_fderiv]
    change (fderiv ℝ (innerNegativeCoordinates d a ∘ e.symm) x) (E (E.symm u)) =
      (fderiv ℝ (innerNegativeCoordinates d a ∘ e.symm) x) (E (E.symm v))
    rw [E.apply_symm_apply, E.apply_symm_apply]
    exact huv
  have ht : innerNegativeCoordinates d a (e.symm x) ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target := by
    change ((globalPieceChart d a).extend (𝓡∂ 4)) (innerNegativeCore d (e.symm x) : GlobalBlowup d) ∈ _
    apply ((globalPieceChart d a).extend (𝓡∂ 4)).map_source
    rw [OpenPartialHomeomorph.extend_source]
    exact hx.2
  have hc := (original_atlas_applied d).2.2.1 a (innerNegativeCoordinates d a (e.symm x)) ht
  exact mul_ne_zero hc (ambient_product_basis_det_ne_zero _ hf)

/-- The same original negative reference time for every angular point. -/
private def negativeSamplePoint (s : UnitS3) : NegativeSeam d :=
  ⟨(s, seamSampleTime d), seamSampleTime_negative d⟩

private theorem negativeSamplePoint_continuous : Continuous (negativeSamplePoint d) := by
  apply Continuous.subtype_mk
  exact continuous_id.prodMk continuous_const

/-- From the actual continuous nonzero outer weighted determinant at the
reference slice, construct an open angular neighborhood on which its chosen
sign is positive. The eventual time extension is a separate transport step. -/
private theorem outer_negative_sample_positive_patch (s : UnitS3)
    (a : GlobalBlowupPieces d)
    (ha : (outerNegativeCore d (negativeSamplePoint d s) : GlobalBlowup d) ∈ (globalPieceChart d a).source) :
    ∃ V : Set UnitS3, IsOpen V ∧ s ∈ V ∧
      ∀ r ∈ V,
        let c := negativeSamplePoint d s
        let x0 := extChartAt Completion.ambientEndModel c c
        let xr := extChartAt Completion.ambientEndModel c (negativeSamplePoint d r)
        negativeSamplePoint d r ∈ (extChartAt Completion.ambientEndModel c).source ∧
        xr ∈ outerNegativeFixedDomain d a c ∧
        0 < coefficientSign (outerNegativeFixedWeightedCoefficient d a c x0) * outerNegativeFixedWeightedCoefficient d a c xr := by
  let c := negativeSamplePoint d s
  let e := extChartAt Completion.ambientEndModel c
  let x0 := e c
  let U := outerNegativeFixedDomain d a c
  let F := outerNegativeFixedWeightedCoefficient d a c
  let σ := coefficientSign (F x0)
  have hx0 : x0 ∈ U := by
    refine ⟨mem_extChartAt_target c, ?_⟩
    change (outerNegativeCore d (e.symm (e c)) : GlobalBlowup d) ∈ (globalPieceChart d a).source
    rw [e.left_inv (mem_extChartAt_source c)]
    exact ha
  have hF := outer_negative_fixed_weighted_continuous d a c
  have hn : F x0 ≠ 0 := outer_negative_fixed_weighted_ne_zero d a c x0 hx0
  have hpos : 0 < σ * F x0 :=
    (coefficient_sign_positive_iff (F x0) (F x0) hn).2 (mul_self_pos.mpr hn)
  let P : Set (Model 3 × ℝ) := U ∩ (fun x => σ * F x) ⁻¹' Set.Ioi 0
  have hP : IsOpen P :=
    (continuousOn_const.mul hF).isOpen_inter_preimage (outer_negative_fixed_domain_open d a c) isOpen_Ioi
  let W : Set (NegativeSeam d) := e.source ∩ e ⁻¹' P
  have hW : IsOpen W := (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c) hP
  let V := (negativeSamplePoint d) ⁻¹' W
  refine ⟨V, hW.preimage (negativeSamplePoint_continuous d), ?_, ?_⟩
  · exact ⟨mem_extChartAt_source c, hx0, hpos⟩
  · intro r hr
    exact hr

/-- From the actual continuous nonzero inner weighted determinant at the
reference slice, construct an open angular neighborhood on which its chosen
sign is positive. The eventual time extension is a separate transport step. -/
private theorem inner_negative_sample_positive_patch (s : UnitS3)
    (a : GlobalBlowupPieces d)
    (ha : (innerNegativeCore d (negativeSamplePoint d s) : GlobalBlowup d) ∈ (globalPieceChart d a).source) :
    ∃ V : Set UnitS3, IsOpen V ∧ s ∈ V ∧
      ∀ r ∈ V,
        let c := negativeSamplePoint d s
        let x0 := extChartAt Completion.ambientEndModel c c
        let xr := extChartAt Completion.ambientEndModel c (negativeSamplePoint d r)
        negativeSamplePoint d r ∈ (extChartAt Completion.ambientEndModel c).source ∧
        xr ∈ innerNegativeFixedDomain d a c ∧
        0 < coefficientSign (innerNegativeFixedWeightedCoefficient d a c x0) * innerNegativeFixedWeightedCoefficient d a c xr := by
  let c := negativeSamplePoint d s
  let e := extChartAt Completion.ambientEndModel c
  let x0 := e c
  let U := innerNegativeFixedDomain d a c
  let F := innerNegativeFixedWeightedCoefficient d a c
  let σ := coefficientSign (F x0)
  have hx0 : x0 ∈ U := by
    refine ⟨mem_extChartAt_target c, ?_⟩
    change (innerNegativeCore d (e.symm (e c)) : GlobalBlowup d) ∈ (globalPieceChart d a).source
    rw [e.left_inv (mem_extChartAt_source c)]
    exact ha
  have hF := inner_negative_fixed_weighted_continuous d a c
  have hn : F x0 ≠ 0 := inner_negative_fixed_weighted_ne_zero d a c x0 hx0
  have hpos : 0 < σ * F x0 :=
    (coefficient_sign_positive_iff (F x0) (F x0) hn).2 (mul_self_pos.mpr hn)
  let P : Set (Model 3 × ℝ) := U ∩ (fun x => σ * F x) ⁻¹' Set.Ioi 0
  have hP : IsOpen P :=
    (continuousOn_const.mul hF).isOpen_inter_preimage (inner_negative_fixed_domain_open d a c) isOpen_Ioi
  let W : Set (NegativeSeam d) := e.source ∩ e ⁻¹' P
  have hW : IsOpen W := (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c) hP
  let V := (negativeSamplePoint d) ⁻¹' W
  refine ⟨V, hW.preimage (negativeSamplePoint_continuous d), ?_, ?_⟩
  · exact ⟨mem_extChartAt_source c, hx0, hpos⟩
  · intro r hr
    exact hr

/-- The fixed negative-seam chart is literally the restriction of the
original B79 native product chart; its coordinates do not introduce another
angular or time convention. -/
private theorem negative_extChart_eq_native (c z : NegativeSeam d) :
    extChartAt Completion.ambientEndModel c z =
      chartAt (ModelProd (Model 3) ℝ) c.val z.val := by
  have hchart : chartAt (ModelProd (Model 3) ℝ) c =
      (chartAt (ModelProd (Model 3) ℝ) c.val).subtypeRestr (s := negativeSeamOpen d) ⟨c⟩ := by
    rfl
  change Completion.ambientEndModel ((chartAt (ModelProd (Model 3) ℝ) c) z) = _
  rw [hchart]
  simp [Completion.ambientEndModel, modelWithCorners_prod_coe, modelWithCornersSelf_coe,
    OpenPartialHomeomorph.subtypeRestr_coe]
  rfl

/-- On the actual negative outer seam the quotient chart is the same
fixed negative-seam chart followed by the original ordered product map. -/
private theorem outer_negative_chart_agrees (c z : NegativeSeam d) :
    CompletionAmbientSmoothAtlas.outerSeamChart d c.val (Completion.outerSeam d z.val) =
      CompletionAmbientSmoothAtlas.productToModel4 (extChartAt Completion.ambientEndModel c z) := by
  rw [negative_extChart_eq_native d c z]
  rw [CompletionAmbientSmoothAtlas.outerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

/-- On the actual negative inner seam the quotient chart is the same
fixed negative-seam chart followed by the original ordered product map. -/
private theorem inner_negative_chart_agrees (c z : NegativeSeam d) :
    CompletionAmbientSmoothAtlas.innerSeamChart d c.val (Completion.innerSeam d z.val) =
      CompletionAmbientSmoothAtlas.productToModel4 (extChartAt Completion.ambientEndModel c z) := by
  rw [negative_extChart_eq_native d c z]
  rw [CompletionAmbientSmoothAtlas.innerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

/-- On the actual negative outer seam the 3+1 parameter differential is
a bijection onto the original 4D core tangent fiber. -/
private theorem outer_negative_core_mfderiv_bijective (z : NegativeSeam d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    Function.Bijective (mfderiv Completion.ambientEndModel (𝓡∂ 4)
      (fun x : NegativeSeam d => (outerNegativeCore d x : GlobalBlowup d)) z) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  have hi := outer_negative_core_mfderiv_injective d z
  have hdim : Module.finrank ℝ (TangentSpace Completion.ambientEndModel z) =
      Module.finrank ℝ (TangentSpace (𝓡∂ 4) (outerNegativeCore d z : GlobalBlowup d)) := by
    change Module.finrank ℝ (Model 3 × ℝ) = Module.finrank ℝ (Model 4)
    simp [Module.finrank_prod, finrank_euclideanSpace_fin]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

private def outerNegativeCoreTangentEquiv (z : NegativeSeam d) :
    TangentSpace Completion.ambientEndModel z ≃ₗ[ℝ]
      TangentSpace (𝓡∂ 4) (outerNegativeCore d z : GlobalBlowup d) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  exact LinearEquiv.ofBijective
    (mfderiv Completion.ambientEndModel (𝓡∂ 4)
      (fun x : NegativeSeam d => (outerNegativeCore d x : GlobalBlowup d)) z).toLinearMap
    (outer_negative_core_mfderiv_bijective d z)

/-- On the actual negative inner seam the 3+1 parameter differential is
a bijection onto the original 4D core tangent fiber. -/
private theorem inner_negative_core_mfderiv_bijective (z : NegativeSeam d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    Function.Bijective (mfderiv Completion.ambientEndModel (𝓡∂ 4)
      (fun x : NegativeSeam d => (innerNegativeCore d x : GlobalBlowup d)) z) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  have hi := inner_negative_core_mfderiv_injective d z
  have hdim : Module.finrank ℝ (TangentSpace Completion.ambientEndModel z) =
      Module.finrank ℝ (TangentSpace (𝓡∂ 4) (innerNegativeCore d z : GlobalBlowup d)) := by
    change Module.finrank ℝ (Model 3 × ℝ) = Module.finrank ℝ (Model 4)
    simp [Module.finrank_prod, finrank_euclideanSpace_fin]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

private def innerNegativeCoreTangentEquiv (z : NegativeSeam d) :
    TangentSpace Completion.ambientEndModel z ≃ₗ[ℝ]
      TangentSpace (𝓡∂ 4) (innerNegativeCore d z : GlobalBlowup d) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  exact LinearEquiv.ofBijective
    (mfderiv Completion.ambientEndModel (𝓡∂ 4)
      (fun x : NegativeSeam d => (innerNegativeCore d x : GlobalBlowup d)) z).toLinearMap
    (inner_negative_core_mfderiv_bijective d z)

/-- Fixed product-chart basis transported to the actual negative-seam
tangent fiber; the ordered B79 equivalence is used literally. -/
private def negativeFixedChartBasis (c : NegativeSeam d) (x : Model 3 × ℝ)
    (i : Fin 4) : TangentSpace Completion.ambientEndModel
      ((extChartAt Completion.ambientEndModel c).symm x) :=
  mfderiv 𝓘(ℝ, Model 3 × ℝ) Completion.ambientEndModel
    (extChartAt Completion.ambientEndModel c).symm x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))

/-- The fixed negative chart basis transported to the original outer
core tangent fiber by the actual collar derivative. -/
private def outerNegativeFixedCoreFrame (c : NegativeSeam d) (x : Model 3 × ℝ) :
    Fin 4 → TangentSpace (𝓡∂ 4)
      (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d) :=
  fun i => mfderiv Completion.ambientEndModel (𝓡∂ 4)
    (fun z : NegativeSeam d => (outerNegativeCore d z : GlobalBlowup d))
      ((extChartAt Completion.ambientEndModel c).symm x) (negativeFixedChartBasis d c x i)

/-- Exact chain rule: the original chart coordinates of this actual core
frame equal the fixed-coordinate Jacobian columns. -/
private theorem outer_fixed_core_frame_coordinates
    (a : GlobalBlowupPieces d) (c : NegativeSeam d) (x : Model 3 × ℝ)
    (hx : x ∈ outerNegativeFixedDomain d a c) (i : Fin 4) :
    let z := (extChartAt Completion.ambientEndModel c).symm x
    let p := (outerNegativeCore d z : GlobalBlowup d)
    mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p
      (outerNegativeFixedCoreFrame d c x i) =
      fderiv ℝ (outerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) x
        (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  let e := extChartAt Completion.ambientEndModel c
  let z := e.symm x
  have hm : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hchart := (globalPieceChart d a).mdifferentiableAt_extend hm hx.2
  have hcore : MDifferentiableAt Completion.ambientEndModel (𝓡∂ 4)
      (fun w : NegativeSeam d => (outerNegativeCore d w : GlobalBlowup d)) z :=
    (outer_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)
  have hfixed : MDifferentiableAt 𝓘(ℝ, Model 3 × ℝ) Completion.ambientEndModel e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := Completion.ambientEndModel) (n := ∞) c x hx.1).contMDiffAt
      ((isOpen_extChartAt_target (I := Completion.ambientEndModel) c).mem_nhds hx.1)).mdifferentiableAt (by simp)
  have hcoord : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ, Model 4)
      (outerNegativeCoordinates d a) z := by
    change MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ, Model 4)
      (((globalPieceChart d a).extend (𝓡∂ 4)) ∘
        (fun w : NegativeSeam d => (outerNegativeCore d w : GlobalBlowup d))) z
    exact hchart.comp z hcore
  have h1 := mvfderiv_comp_apply z hchart hcore (negativeFixedChartBasis d c x i)
  have h2 := mvfderiv_comp_apply x hcoord hfixed
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))
  simpa [outerNegativeFixedCoreFrame, negativeFixedChartBasis, outerNegativeCoordinates, mvfderiv_eq_fderiv,
    Function.comp_def, e, z] using h1.symm.trans h2.symm

/-- The fixed negative chart basis transported to the original inner
core tangent fiber by the actual collar derivative. -/
private def innerNegativeFixedCoreFrame (c : NegativeSeam d) (x : Model 3 × ℝ) :
    Fin 4 → TangentSpace (𝓡∂ 4)
      (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d) :=
  fun i => mfderiv Completion.ambientEndModel (𝓡∂ 4)
    (fun z : NegativeSeam d => (innerNegativeCore d z : GlobalBlowup d))
      ((extChartAt Completion.ambientEndModel c).symm x) (negativeFixedChartBasis d c x i)

/-- Exact chain rule: the original chart coordinates of this actual core
frame equal the fixed-coordinate Jacobian columns. -/
private theorem inner_fixed_core_frame_coordinates
    (a : GlobalBlowupPieces d) (c : NegativeSeam d) (x : Model 3 × ℝ)
    (hx : x ∈ innerNegativeFixedDomain d a c) (i : Fin 4) :
    let z := (extChartAt Completion.ambientEndModel c).symm x
    let p := (innerNegativeCore d z : GlobalBlowup d)
    mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p
      (innerNegativeFixedCoreFrame d c x i) =
      fderiv ℝ (innerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) x
        (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  let e := extChartAt Completion.ambientEndModel c
  let z := e.symm x
  have hm : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hchart := (globalPieceChart d a).mdifferentiableAt_extend hm hx.2
  have hcore : MDifferentiableAt Completion.ambientEndModel (𝓡∂ 4)
      (fun w : NegativeSeam d => (innerNegativeCore d w : GlobalBlowup d)) z :=
    (inner_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)
  have hfixed : MDifferentiableAt 𝓘(ℝ, Model 3 × ℝ) Completion.ambientEndModel e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := Completion.ambientEndModel) (n := ∞) c x hx.1).contMDiffAt
      ((isOpen_extChartAt_target (I := Completion.ambientEndModel) c).mem_nhds hx.1)).mdifferentiableAt (by simp)
  have hcoord : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ, Model 4)
      (innerNegativeCoordinates d a) z := by
    change MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ, Model 4)
      (((globalPieceChart d a).extend (𝓡∂ 4)) ∘
        (fun w : NegativeSeam d => (innerNegativeCore d w : GlobalBlowup d))) z
    exact hchart.comp z hcore
  have h1 := mvfderiv_comp_apply z hchart hcore (negativeFixedChartBasis d c x i)
  have h2 := mvfderiv_comp_apply x hcoord hfixed
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))
  simpa [innerNegativeFixedCoreFrame, negativeFixedChartBasis, innerNegativeCoordinates, mvfderiv_eq_fderiv,
    Function.comp_def, e, z] using h1.symm.trans h2.symm

/-- Apply the chosen ray sign to one vector, so the determinant changes
by exactly that sign in dimension four. -/
private def outerNegativeSignedCoreFrame (c : NegativeSeam d) (x : Model 3 × ℝ) (σ : ℝ) :
    Fin 4 → TangentSpace (𝓡∂ 4)
      (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d) :=
  Function.update (outerNegativeFixedCoreFrame d c x) 0 (σ • outerNegativeFixedCoreFrame d c x 0)

/-- The positive fixed-coordinate weighted determinant constructs an actual
original positive frame, with its original chart witness, at every point of
the negative overlap. -/
private theorem outer_negative_signed_frame_positive
    (a : GlobalBlowupPieces d) (c : NegativeSeam d) (x : Model 3 × ℝ)
    (σ : ℝ) (hx : x ∈ outerNegativeFixedDomain d a c)
    (hσ : 0 < σ * outerNegativeFixedWeightedCoefficient d a c x) :
    Completion.PositiveAmbientFrame d
      (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)
      (outerNegativeSignedCoreFrame d c x σ) := by
  classical
  let z := (extChartAt Completion.ambientEndModel c).symm x
  let p : GlobalBlowup d := outerNegativeCore d z
  let L := mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p
  let w := outerNegativeFixedCoreFrame d c x
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let v := outerNegativeSignedCoreFrame d c x σ
  have hupdate : (fun i => L (v i)) =
      Function.update (fun i => L (w i)) 0 (σ • L (w 0)) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp only [v, w, outerNegativeSignedCoreFrame, Function.update_self, map_smul]
    · simp only [v, w, outerNegativeSignedCoreFrame, Function.update_of_ne hi]
  have hdet : B.det (fun i => L (v i)) = σ * B.det (fun i => L (w i)) := by
    rw [hupdate]
    simp
  have hcols : (fun i => L (w i)) =
      (fun i => fderiv ℝ (outerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) x
        (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
    funext i
    exact outer_fixed_core_frame_coordinates d a c x hx i
  refine ⟨a, hx.2, ?_⟩
  change 0 < globalOrientationCoefficient d a (outerNegativeCoordinates d a z) * B.det (fun i => L (v i))
  rw [hdet, hcols]
  change 0 < σ * (globalOrientationCoefficient d a (outerNegativeCoordinates d a z) *
    B.det (fun i => fderiv ℝ (outerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) x
      (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))) at hσ
  convert hσ using 1 <;> ring

/-- Apply the chosen ray sign to one vector, so the determinant changes
by exactly that sign in dimension four. -/
private def innerNegativeSignedCoreFrame (c : NegativeSeam d) (x : Model 3 × ℝ) (σ : ℝ) :
    Fin 4 → TangentSpace (𝓡∂ 4)
      (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d) :=
  Function.update (innerNegativeFixedCoreFrame d c x) 0 (σ • innerNegativeFixedCoreFrame d c x 0)

/-- The positive fixed-coordinate weighted determinant constructs an actual
original positive frame, with its original chart witness, at every point of
the negative overlap. -/
private theorem inner_negative_signed_frame_positive
    (a : GlobalBlowupPieces d) (c : NegativeSeam d) (x : Model 3 × ℝ)
    (σ : ℝ) (hx : x ∈ innerNegativeFixedDomain d a c)
    (hσ : 0 < σ * innerNegativeFixedWeightedCoefficient d a c x) :
    Completion.PositiveAmbientFrame d
      (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)
      (innerNegativeSignedCoreFrame d c x σ) := by
  classical
  let z := (extChartAt Completion.ambientEndModel c).symm x
  let p : GlobalBlowup d := innerNegativeCore d z
  let L := mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p
  let w := innerNegativeFixedCoreFrame d c x
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let v := innerNegativeSignedCoreFrame d c x σ
  have hupdate : (fun i => L (v i)) =
      Function.update (fun i => L (w i)) 0 (σ • L (w 0)) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp only [v, w, innerNegativeSignedCoreFrame, Function.update_self, map_smul]
    · simp only [v, w, innerNegativeSignedCoreFrame, Function.update_of_ne hi]
  have hdet : B.det (fun i => L (v i)) = σ * B.det (fun i => L (w i)) := by
    rw [hupdate]
    simp
  have hcols : (fun i => L (w i)) =
      (fun i => fderiv ℝ (innerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) x
        (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
    funext i
    exact inner_fixed_core_frame_coordinates d a c x hx i
  refine ⟨a, hx.2, ?_⟩
  change 0 < globalOrientationCoefficient d a (innerNegativeCoordinates d a z) * B.det (fun i => L (v i))
  rw [hdet, hcols]
  change 0 < σ * (globalOrientationCoefficient d a (innerNegativeCoordinates d a z) *
    B.det (fun i => fderiv ℝ (innerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) x
      (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))) at hσ
  convert hσ using 1 <;> ring

/-- The actual outer seam chart sends the original fixed core frame,
after the B97 core derivative, to the ordered Euclidean basis. -/
private theorem outer_fixed_core_frame_quotient_coordinates
    (c : NegativeSeam d) (x : Model 3 × ℝ)
    (hx : x ∈ (extChartAt Completion.ambientEndModel c).target) (i : Fin 4) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let z := (extChartAt Completion.ambientEndModel c).symm x
    let p := (outerNegativeCore d z : GlobalBlowup d)
    let chart := CompletionAmbientSmoothAtlas.outerSeamChart d c.val
    mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
      (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p
        (outerNegativeFixedCoreFrame d c x i)) = EuclideanSpace.basisFun (Fin 4) ℝ i := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let e := extChartAt Completion.ambientEndModel c
  let z := e.symm x
  let p : GlobalBlowup d := outerNegativeCore d z
  let chart := CompletionAmbientSmoothAtlas.outerSeamChart d c.val
  have hz : z ∈ e.source := e.map_target hx
  have hnative : z.val ∈ (chartAt (ModelProd (Model 3) ℝ) c.val).source := by
    have hz' : z ∈ (chartAt (ModelProd (Model 3) ℝ) c).source := by
      simpa [e, extChartAt_source] using hz
    change z ∈ ((chartAt (ModelProd (Model 3) ℝ) c.val).subtypeRestr (⟨c⟩ : Nonempty (negativeSeamOpen d))).source at hz'
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hz'
    exact hz'
  have hsource : Completion.ambientCore d p ∈ chart.source := by
    have hseam : Completion.outerSeam d z.val ∈ chart.source := by
      rw [show chart = CompletionAmbientSmoothAtlas.outerSeamChart d c.val by rfl,
        CompletionAmbientSmoothAtlas.outerSeamChart,
        OpenPartialHomeomorph.lift_openEmbedding_source]
      refine ⟨z.val, ?_, rfl⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hnative, by simp⟩
    have hid : Completion.ambientCore d p = Completion.outerSeam d z.val := by
      simpa only [p, CompletionAmbientSmoothAtlas.ambientInteriorMap] using
        outer_negative_identification d z
    rw [← hid] at hseam
    exact hseam
  have hm : chart ∈ IsManifold.maximalAtlas (𝓡 4) 1 (Completion.Ambient d) :=
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓡 4) (by simp)) (A.outer_charts c.val)
  have hchartMD := chart.mdifferentiableAt_extend hm hsource
  have hcoreMD : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p :=
    A.core_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hnegMD : MDifferentiableAt Completion.ambientEndModel (𝓡∂ 4)
      (fun w : NegativeSeam d => (outerNegativeCore d w : GlobalBlowup d)) z :=
    (outer_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)
  have hinvMD : MDifferentiableAt 𝓘(ℝ, Model 3 × ℝ) Completion.ambientEndModel e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := Completion.ambientEndModel) (n := ∞) c x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := Completion.ambientEndModel) c).mem_nhds hx)).mdifferentiableAt (by simp)
  let F : NegativeSeam d → Model 4 := fun w =>
    (chart.extend (𝓡 4)) (Completion.ambientCore d (outerNegativeCore d w : GlobalBlowup d))
  have hFMD : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ, Model 4) F z := by
    exact hchartMD.comp z (hcoreMD.comp z hnegMD)
  have heq : (F ∘ e.symm) =ᶠ[𝓝 x] (fun y => CompletionAmbientSmoothAtlas.productToModel4 y) := by
    filter_upwards [(isOpen_extChartAt_target (I := Completion.ambientEndModel) c).mem_nhds hx] with y hy
    have hid : Completion.ambientCore d (outerNegativeCore d (e.symm y) : GlobalBlowup d) =
        Completion.outerSeam d (e.symm y).val := by
      simpa [CompletionAmbientSmoothAtlas.ambientInteriorMap] using outer_negative_identification d (e.symm y)
    simp only [Function.comp_apply, F, hid, chart, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, id_eq]
    rw [outer_negative_chart_agrees d c (e.symm y), e.right_inv hy]
  have hfderiv : fderiv ℝ (F ∘ e.symm) x = CompletionAmbientSmoothAtlas.productToModel4.toContinuousLinearMap := by
    rw [heq.fderiv_eq]
    exact CompletionAmbientSmoothAtlas.productToModel4.toContinuousLinearMap.hasFDerivAt.fderiv
  let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
    (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i))
  have hpoint := mvfderiv_comp_apply x hFMD hinvMD u
  rw [mvfderiv_eq_fderiv, hfderiv] at hpoint
  have hinner := mfderiv_comp z hcoreMD hnegMD
  have hchain := mvfderiv_comp_apply z hchartMD (hcoreMD.comp z hnegMD)
    (negativeFixedChartBasis d c x i)
  change mvfderiv Completion.ambientEndModel F z (negativeFixedChartBasis d c x i) =
    mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
      ((mfderiv Completion.ambientEndModel (𝓡 4)
        (Completion.ambientCore d ∘
          fun w : NegativeSeam d => (outerNegativeCore d w : GlobalBlowup d)) z)
        (negativeFixedChartBasis d c x i)) at hchain
  rw [hinner] at hchain
  simp only [ContinuousLinearMap.comp_apply] at hchain
  simpa [F, u, negativeFixedChartBasis, outerNegativeFixedCoreFrame, Function.comp_def,
    ContinuousLinearMap.comp_apply, e, z, p, chart] using hchain.symm.trans hpoint.symm

/-- The actual inner seam chart sends the original fixed core frame,
after the B97 core derivative, to the ordered Euclidean basis. -/
private theorem inner_fixed_core_frame_quotient_coordinates
    (c : NegativeSeam d) (x : Model 3 × ℝ)
    (hx : x ∈ (extChartAt Completion.ambientEndModel c).target) (i : Fin 4) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let z := (extChartAt Completion.ambientEndModel c).symm x
    let p := (innerNegativeCore d z : GlobalBlowup d)
    let chart := CompletionAmbientSmoothAtlas.innerSeamChart d c.val
    mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
      (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p
        (innerNegativeFixedCoreFrame d c x i)) = EuclideanSpace.basisFun (Fin 4) ℝ i := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let e := extChartAt Completion.ambientEndModel c
  let z := e.symm x
  let p : GlobalBlowup d := innerNegativeCore d z
  let chart := CompletionAmbientSmoothAtlas.innerSeamChart d c.val
  have hz : z ∈ e.source := e.map_target hx
  have hnative : z.val ∈ (chartAt (ModelProd (Model 3) ℝ) c.val).source := by
    have hz' : z ∈ (chartAt (ModelProd (Model 3) ℝ) c).source := by
      simpa [e, extChartAt_source] using hz
    change z ∈ ((chartAt (ModelProd (Model 3) ℝ) c.val).subtypeRestr (⟨c⟩ : Nonempty (negativeSeamOpen d))).source at hz'
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hz'
    exact hz'
  have hsource : Completion.ambientCore d p ∈ chart.source := by
    have hseam : Completion.innerSeam d z.val ∈ chart.source := by
      rw [show chart = CompletionAmbientSmoothAtlas.innerSeamChart d c.val by rfl,
        CompletionAmbientSmoothAtlas.innerSeamChart,
        OpenPartialHomeomorph.lift_openEmbedding_source]
      refine ⟨z.val, ?_, rfl⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hnative, by simp⟩
    have hid : Completion.ambientCore d p = Completion.innerSeam d z.val := by
      simpa only [p, CompletionAmbientSmoothAtlas.ambientInteriorMap] using
        inner_negative_identification d z
    rw [← hid] at hseam
    exact hseam
  have hm : chart ∈ IsManifold.maximalAtlas (𝓡 4) 1 (Completion.Ambient d) :=
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓡 4) (by simp)) (A.inner_charts c.val)
  have hchartMD := chart.mdifferentiableAt_extend hm hsource
  have hcoreMD : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p :=
    A.core_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hnegMD : MDifferentiableAt Completion.ambientEndModel (𝓡∂ 4)
      (fun w : NegativeSeam d => (innerNegativeCore d w : GlobalBlowup d)) z :=
    (inner_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)
  have hinvMD : MDifferentiableAt 𝓘(ℝ, Model 3 × ℝ) Completion.ambientEndModel e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := Completion.ambientEndModel) (n := ∞) c x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := Completion.ambientEndModel) c).mem_nhds hx)).mdifferentiableAt (by simp)
  let F : NegativeSeam d → Model 4 := fun w =>
    (chart.extend (𝓡 4)) (Completion.ambientCore d (innerNegativeCore d w : GlobalBlowup d))
  have hFMD : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ, Model 4) F z := by
    exact hchartMD.comp z (hcoreMD.comp z hnegMD)
  have heq : (F ∘ e.symm) =ᶠ[𝓝 x] (fun y => CompletionAmbientSmoothAtlas.productToModel4 y) := by
    filter_upwards [(isOpen_extChartAt_target (I := Completion.ambientEndModel) c).mem_nhds hx] with y hy
    have hid : Completion.ambientCore d (innerNegativeCore d (e.symm y) : GlobalBlowup d) =
        Completion.innerSeam d (e.symm y).val := by
      simpa [CompletionAmbientSmoothAtlas.ambientInteriorMap] using inner_negative_identification d (e.symm y)
    simp only [Function.comp_apply, F, hid, chart, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, id_eq]
    rw [inner_negative_chart_agrees d c (e.symm y), e.right_inv hy]
  have hfderiv : fderiv ℝ (F ∘ e.symm) x = CompletionAmbientSmoothAtlas.productToModel4.toContinuousLinearMap := by
    rw [heq.fderiv_eq]
    exact CompletionAmbientSmoothAtlas.productToModel4.toContinuousLinearMap.hasFDerivAt.fderiv
  let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
    (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i))
  have hpoint := mvfderiv_comp_apply x hFMD hinvMD u
  rw [mvfderiv_eq_fderiv, hfderiv] at hpoint
  have hinner := mfderiv_comp z hcoreMD hnegMD
  have hchain := mvfderiv_comp_apply z hchartMD (hcoreMD.comp z hnegMD)
    (negativeFixedChartBasis d c x i)
  change mvfderiv Completion.ambientEndModel F z (negativeFixedChartBasis d c x i) =
    mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
      ((mfderiv Completion.ambientEndModel (𝓡 4)
        (Completion.ambientCore d ∘
          fun w : NegativeSeam d => (innerNegativeCore d w : GlobalBlowup d)) z)
        (negativeFixedChartBasis d c x i)) at hchain
  rw [hinner] at hchain
  simp only [ContinuousLinearMap.comp_apply] at hchain
  simpa [F, u, negativeFixedChartBasis, innerNegativeFixedCoreFrame, Function.comp_def,
    ContinuousLinearMap.comp_apply, e, z, p, chart] using hchain.symm.trans hpoint.symm

/-- The actual signed fixed core frame pushes to the quotient chart with
unit positive value, for either allowed sign. -/
private theorem outer_negative_signed_frame_chart_value
    (c : NegativeSeam d) (x : Model 3 × ℝ)
    (hx : x ∈ (extChartAt Completion.ambientEndModel c).target)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)
    completionChartForm d σ (CompletionAmbientSmoothAtlas.outerSeamChart d c.val) (Completion.ambientCore d p)
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (outerNegativeSignedCoreFrame d c x σ i)) = 1 := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let p := (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)
  let chart := CompletionAmbientSmoothAtlas.outerSeamChart d c.val
  let w := outerNegativeFixedCoreFrame d c x
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hbase (i : Fin 4) : mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
      (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (w i)) = B i := by
    exact outer_fixed_core_frame_quotient_coordinates d c x hx i
  have hcoords : (fun i => mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
      (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (outerNegativeSignedCoreFrame d c x σ i))) =
      Function.update B 0 (σ • B 0) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simpa only [outerNegativeSignedCoreFrame, Function.update_self, map_smul] using
        congrArg (fun y : Model 4 => σ • y) (hbase 0)
    · simpa only [outerNegativeSignedCoreFrame, Function.update_of_ne hi] using hbase i
  have hdet : B.det (Function.update B 0 (σ • B 0)) = σ := by
    simp only [AlternatingMap.map_update_smul, Function.update_eq_self, B.det_self, smul_eq_mul, mul_one]
  rw [completionChartForm_apply, hcoords]
  change coefficientSign σ * B.det (Function.update B 0 (σ • B 0)) = 1
  rw [hdet]
  rcases hσ with rfl | rfl <;> norm_num [coefficientSign]

/-- The actual signed fixed core frame pushes to the quotient chart with
unit positive value, for either allowed sign. -/
private theorem inner_negative_signed_frame_chart_value
    (c : NegativeSeam d) (x : Model 3 × ℝ)
    (hx : x ∈ (extChartAt Completion.ambientEndModel c).target)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)
    completionChartForm d σ (CompletionAmbientSmoothAtlas.innerSeamChart d c.val) (Completion.ambientCore d p)
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (innerNegativeSignedCoreFrame d c x σ i)) = 1 := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let p := (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)
  let chart := CompletionAmbientSmoothAtlas.innerSeamChart d c.val
  let w := innerNegativeFixedCoreFrame d c x
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hbase (i : Fin 4) : mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
      (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (w i)) = B i := by
    exact inner_fixed_core_frame_quotient_coordinates d c x hx i
  have hcoords : (fun i => mvfderiv (𝓡 4) (chart.extend (𝓡 4)) (Completion.ambientCore d p)
      (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (innerNegativeSignedCoreFrame d c x σ i))) =
      Function.update B 0 (σ • B 0) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simpa only [innerNegativeSignedCoreFrame, Function.update_self, map_smul] using
        congrArg (fun y : Model 4 => σ • y) (hbase 0)
    · simpa only [innerNegativeSignedCoreFrame, Function.update_of_ne hi] using hbase i
  have hdet : B.det (Function.update B 0 (σ • B 0)) = σ := by
    simp only [AlternatingMap.map_update_smul, Function.update_eq_self, B.det_self, smul_eq_mul, mul_one]
  rw [completionChartForm_apply, hcoords]
  change coefficientSign σ * B.det (Function.update B 0 (σ • B 0)) = 1
  rw [hdet]
  rcases hσ with rfl | rfl <;> norm_num [coefficientSign]

/-- On every negative-seam overlap point where the actual weighted fixed
Jacobian has the selected sign, the signed B79 quotient chart form and the
transported original chart form have the same positive ray. -/
private theorem outer_negative_signed_chart_positive_ray
    (a : GlobalBlowupPieces d) (c : NegativeSeam d) (x : Model 3 × ℝ)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hx : x ∈ outerNegativeFixedDomain d a c) (hpos : 0 < σ * outerNegativeFixedWeightedCoefficient d a c x) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)
    ∃ k : ℝ, 0 < k ∧
      completionChartForm d σ (CompletionAmbientSmoothAtlas.outerSeamChart d c.val) (Completion.ambientCore d p) =
        k • pushedCoreChartForm d a p := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let p := (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)
  let v := outerNegativeSignedCoreFrame d c x σ
  have hv : Completion.PositiveAmbientFrame d p v :=
    outer_negative_signed_frame_positive d a c x σ hx hpos
  have hα : 0 < completionChartForm d σ (CompletionAmbientSmoothAtlas.outerSeamChart d c.val) (Completion.ambientCore d p)
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) := by
    rw [outer_negative_signed_frame_chart_value d c x hx.1 σ hσ]
    norm_num
  have hβ := pushedCoreChartForm_positive_every_original_frame d p v hv a hx.2
  exact topForms_positive_proportional _ _ _ hα hβ

/-- On every negative-seam overlap point where the actual weighted fixed
Jacobian has the selected sign, the signed B79 quotient chart form and the
transported original chart form have the same positive ray. -/
private theorem inner_negative_signed_chart_positive_ray
    (a : GlobalBlowupPieces d) (c : NegativeSeam d) (x : Model 3 × ℝ)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hx : x ∈ innerNegativeFixedDomain d a c) (hpos : 0 < σ * innerNegativeFixedWeightedCoefficient d a c x) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)
    ∃ k : ℝ, 0 < k ∧
      completionChartForm d σ (CompletionAmbientSmoothAtlas.innerSeamChart d c.val) (Completion.ambientCore d p) =
        k • pushedCoreChartForm d a p := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let p := (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)
  let v := innerNegativeSignedCoreFrame d c x σ
  have hv : Completion.PositiveAmbientFrame d p v :=
    inner_negative_signed_frame_positive d a c x σ hx hpos
  have hα : 0 < completionChartForm d σ (CompletionAmbientSmoothAtlas.innerSeamChart d c.val) (Completion.ambientCore d p)
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) := by
    rw [inner_negative_signed_frame_chart_value d c x hx.1 σ hσ]
    norm_num
  have hβ := pushedCoreChartForm_positive_every_original_frame d p v hv a hx.2
  exact topForms_positive_proportional _ _ _ hα hβ

/-- There is an actual angular reference-slice patch on which one fixed
signed B79 quotient chart lies on the original core positive ray. -/
private theorem outer_sample_patch_same_positive_ray (s : UnitS3)
    (a : GlobalBlowupPieces d)
    (ha : (outerNegativeCore d (negativeSamplePoint d s) : GlobalBlowup d) ∈ (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let c := negativeSamplePoint d s
    let σ := coefficientSign (outerNegativeFixedWeightedCoefficient d a c (extChartAt Completion.ambientEndModel c c))
    ∃ V : Set UnitS3, IsOpen V ∧ s ∈ V ∧ V ⊆ (chartAt (Model 3) s).source ∧ ∀ r ∈ V,
      let p := (outerSampleCore d r).val
      p ∈ (globalPieceChart d a).source ∧
        0 < σ * outerNegativeFixedWeightedCoefficient d a c (extChartAt Completion.ambientEndModel c (negativeSamplePoint d r)) ∧
        ∃ k : ℝ, 0 < k ∧
        completionChartForm d σ (CompletionAmbientSmoothAtlas.outerSeamChart d (s, seamSampleTime d)) (Completion.ambientCore d p) =
          k • pushedCoreChartForm d a p := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let c := negativeSamplePoint d s
  let σ := coefficientSign (outerNegativeFixedWeightedCoefficient d a c (extChartAt Completion.ambientEndModel c c))
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ, coefficientSign]
    split <;> simp
  obtain ⟨V, hV, hs, hpatch⟩ := outer_negative_sample_positive_patch d s a ha
  let V' := V ∩ (chartAt (Model 3) s).source
  refine ⟨V', hV.inter (chartAt (Model 3) s).open_source,
    ⟨hs, mem_chart_source (Model 3) s⟩, inter_subset_right, ?_⟩
  intro r hr
  let z := negativeSamplePoint d r
  let x := extChartAt Completion.ambientEndModel c z
  have hz := hpatch r hr.1
  have hleft : (extChartAt Completion.ambientEndModel c).symm x = z :=
    (extChartAt Completion.ambientEndModel c).left_inv hz.1
  have hp : (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d) ∈
      (globalPieceChart d a).source := hz.2.1.2
  rw [hleft] at hp
  have h := outer_negative_signed_chart_positive_ray d a c x σ hσ hz.2.1 hz.2.2
  rw [hleft] at h
  refine ⟨?_, ?_, ?_⟩
  · simpa [x, z, c, negativeSamplePoint, outerSampleCore, outerNegativeCore] using hp
  · exact hz.2.2
  · have hp_eq : (outerNegativeCore d z : GlobalBlowup d) = (outerSampleCore d r).val := by
      rfl
    rw [hp_eq] at h
    simpa only [c, σ, negativeSamplePoint] using h

/-- There is an actual angular reference-slice patch on which one fixed
signed B79 quotient chart lies on the original core positive ray. -/
private theorem inner_sample_patch_same_positive_ray (s : UnitS3)
    (a : GlobalBlowupPieces d)
    (ha : (innerNegativeCore d (negativeSamplePoint d s) : GlobalBlowup d) ∈ (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let c := negativeSamplePoint d s
    let σ := coefficientSign (innerNegativeFixedWeightedCoefficient d a c (extChartAt Completion.ambientEndModel c c))
    ∃ V : Set UnitS3, IsOpen V ∧ s ∈ V ∧ V ⊆ (chartAt (Model 3) s).source ∧ ∀ r ∈ V,
      let p := (innerSampleCore d r).val
      p ∈ (globalPieceChart d a).source ∧
        0 < σ * innerNegativeFixedWeightedCoefficient d a c (extChartAt Completion.ambientEndModel c (negativeSamplePoint d r)) ∧
        ∃ k : ℝ, 0 < k ∧
        completionChartForm d σ (CompletionAmbientSmoothAtlas.innerSeamChart d (s, seamSampleTime d)) (Completion.ambientCore d p) =
          k • pushedCoreChartForm d a p := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let c := negativeSamplePoint d s
  let σ := coefficientSign (innerNegativeFixedWeightedCoefficient d a c (extChartAt Completion.ambientEndModel c c))
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ, coefficientSign]
    split <;> simp
  obtain ⟨V, hV, hs, hpatch⟩ := inner_negative_sample_positive_patch d s a ha
  let V' := V ∩ (chartAt (Model 3) s).source
  refine ⟨V', hV.inter (chartAt (Model 3) s).open_source,
    ⟨hs, mem_chart_source (Model 3) s⟩, inter_subset_right, ?_⟩
  intro r hr
  let z := negativeSamplePoint d r
  let x := extChartAt Completion.ambientEndModel c z
  have hz := hpatch r hr.1
  have hleft : (extChartAt Completion.ambientEndModel c).symm x = z :=
    (extChartAt Completion.ambientEndModel c).left_inv hz.1
  have hp : (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d) ∈
      (globalPieceChart d a).source := hz.2.1.2
  rw [hleft] at hp
  have h := inner_negative_signed_chart_positive_ray d a c x σ hσ hz.2.1 hz.2.2
  rw [hleft] at h
  refine ⟨?_, ?_, ?_⟩
  · simpa [x, z, c, negativeSamplePoint, innerSampleCore, innerNegativeCore] using hp
  · exact hz.2.2
  · have hp_eq : (innerNegativeCore d z : GlobalBlowup d) = (innerSampleCore d r).val := by
      rfl
    rw [hp_eq] at h
    simpa only [c, σ, negativeSamplePoint] using h

/-- One actual outer angular patch with its fixed product ray and
original negative-slice compatibility. -/
private structure OuterPositivePatch where
  centre : UnitS3
  original : GlobalBlowupPieces d
  angular : Set UnitS3
  angular_open : IsOpen angular
  centre_mem : centre ∈ angular
  angular_in_chart : angular ⊆ (chartAt (Model 3) centre).source
  sign : ℝ
  sign_unit : sign = 1 ∨ sign = -1
  sample_ray : let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∀ r ∈ angular,
      let p := (outerSampleCore d r).val
      p ∈ (globalPieceChart d original).source ∧
        0 < sign * outerNegativeFixedWeightedCoefficient d original (negativeSamplePoint d centre)
          (extChartAt Completion.ambientEndModel (negativeSamplePoint d centre) (negativeSamplePoint d r)) ∧
        ∃ k : ℝ, 0 < k ∧
        completionChartForm d sign (CompletionAmbientSmoothAtlas.outerSeamChart d (centre, seamSampleTime d)) (Completion.ambientCore d p) =
          k • pushedCoreChartForm d original p

/-- Each original sphere point has a positive angular patch constructed from
the actual original atlas and actual negative seam. -/
private theorem outer_positive_patch_exists (s : UnitS3) :
    ∃ P : OuterPositivePatch d, P.centre = s := by
  let c := negativeSamplePoint d s
  obtain ⟨a, ha⟩ := (original_atlas_applied d).1 (outerSampleCore d s).val
  have ha' : (outerNegativeCore d c : GlobalBlowup d) ∈ (globalPieceChart d a).source := by
    simpa [c, negativeSamplePoint, outerNegativeCore, outerSampleCore] using ha
  obtain ⟨V, hV, hs, hsub, hray⟩ := outer_sample_patch_same_positive_ray d s a ha'
  let σ := coefficientSign (outerNegativeFixedWeightedCoefficient d a c (extChartAt Completion.ambientEndModel c c))
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ, coefficientSign]
    split <;> simp
  refine ⟨⟨s, a, V, hV, hs, hsub, σ, hσ, ?_⟩, rfl⟩
  exact hray

/-- One actual inner angular patch with its fixed product ray and
original negative-slice compatibility. -/
private structure InnerPositivePatch where
  centre : UnitS3
  original : GlobalBlowupPieces d
  angular : Set UnitS3
  angular_open : IsOpen angular
  centre_mem : centre ∈ angular
  angular_in_chart : angular ⊆ (chartAt (Model 3) centre).source
  sign : ℝ
  sign_unit : sign = 1 ∨ sign = -1
  sample_ray : let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∀ r ∈ angular,
      let p := (innerSampleCore d r).val
      p ∈ (globalPieceChart d original).source ∧
        0 < sign * innerNegativeFixedWeightedCoefficient d original (negativeSamplePoint d centre)
          (extChartAt Completion.ambientEndModel (negativeSamplePoint d centre) (negativeSamplePoint d r)) ∧
        ∃ k : ℝ, 0 < k ∧
        completionChartForm d sign (CompletionAmbientSmoothAtlas.innerSeamChart d (centre, seamSampleTime d)) (Completion.ambientCore d p) =
          k • pushedCoreChartForm d original p

/-- Each original sphere point has a positive angular patch constructed from
the actual original atlas and actual negative seam. -/
private theorem inner_positive_patch_exists (s : UnitS3) :
    ∃ P : InnerPositivePatch d, P.centre = s := by
  let c := negativeSamplePoint d s
  obtain ⟨a, ha⟩ := (original_atlas_applied d).1 (innerSampleCore d s).val
  have ha' : (innerNegativeCore d c : GlobalBlowup d) ∈ (globalPieceChart d a).source := by
    simpa [c, negativeSamplePoint, innerNegativeCore, innerSampleCore] using ha
  obtain ⟨V, hV, hs, hsub, hray⟩ := inner_sample_patch_same_positive_ray d s a ha'
  let σ := coefficientSign (innerNegativeFixedWeightedCoefficient d a c (extChartAt Completion.ambientEndModel c c))
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ, coefficientSign]
    split <;> simp
  refine ⟨⟨s, a, V, hV, hs, hsub, σ, hσ, ?_⟩, rfl⟩
  exact hray

/-- Exact weighted value of the actual signed fixed core frame in any
original chart containing the negative seam point. -/
private theorem outer_negative_signed_frame_weighted_value
    (a : GlobalBlowupPieces d) (c : NegativeSeam d) (x : Model 3 × ℝ)
    (σ : ℝ) (hx : x ∈ outerNegativeFixedDomain d a c) :
    let p := (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)
    globalOrientationCoefficient d a (((globalPieceChart d a).extend (𝓡∂ 4)) p) *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p
          (outerNegativeSignedCoreFrame d c x σ i)) = σ * outerNegativeFixedWeightedCoefficient d a c x := by
  classical
  let z := (extChartAt Completion.ambientEndModel c).symm x
  let p : GlobalBlowup d := outerNegativeCore d z
  let L := mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p
  let w := outerNegativeFixedCoreFrame d c x
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let v := outerNegativeSignedCoreFrame d c x σ
  have hupdate : (fun i => L (v i)) = Function.update (fun i => L (w i)) 0 (σ • L (w 0)) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp only [v, w, outerNegativeSignedCoreFrame, Function.update_self, map_smul]
    · simp only [v, w, outerNegativeSignedCoreFrame, Function.update_of_ne hi]
  have hdet : B.det (fun i => L (v i)) = σ * B.det (fun i => L (w i)) := by
    rw [hupdate]
    simp
  have hcols : (fun i => L (w i)) =
      (fun i => fderiv ℝ (outerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) x
        (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
    funext i
    exact outer_fixed_core_frame_coordinates d a c x hx i
  change globalOrientationCoefficient d a (outerNegativeCoordinates d a z) * B.det (fun i => L (v i)) = _
  rw [hdet, hcols]
  simp only [outerNegativeFixedWeightedCoefficient]
  ring

/-- Original chart changes preserve the sign of the fixed-coordinate
weighted Jacobian; this applies to both choices of sign. -/
private theorem outer_negative_fixed_sign_coherent
    (a b : GlobalBlowupPieces d) (c : NegativeSeam d) (x : Model 3 × ℝ)
    (σ : ℝ) (ha : x ∈ outerNegativeFixedDomain d a c) (hb : x ∈ outerNegativeFixedDomain d b c)
    (hpos : 0 < σ * outerNegativeFixedWeightedCoefficient d a c x) : 0 < σ * outerNegativeFixedWeightedCoefficient d b c x := by
  let p : GlobalBlowup d := outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x)
  let v := outerNegativeSignedCoreFrame d c x σ
  have hv : Completion.PositiveAmbientFrame d p v :=
    outer_negative_signed_frame_positive d a c x σ ha hpos
  have hbpos := positive_frame_in_every_original_chart d p v hv b hb.2
  rw [outer_negative_signed_frame_weighted_value d b c x σ hb] at hbpos
  exact hbpos

/-- Exact weighted value of the actual signed fixed core frame in any
original chart containing the negative seam point. -/
private theorem inner_negative_signed_frame_weighted_value
    (a : GlobalBlowupPieces d) (c : NegativeSeam d) (x : Model 3 × ℝ)
    (σ : ℝ) (hx : x ∈ innerNegativeFixedDomain d a c) :
    let p := (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d)
    globalOrientationCoefficient d a (((globalPieceChart d a).extend (𝓡∂ 4)) p) *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p
          (innerNegativeSignedCoreFrame d c x σ i)) = σ * innerNegativeFixedWeightedCoefficient d a c x := by
  classical
  let z := (extChartAt Completion.ambientEndModel c).symm x
  let p : GlobalBlowup d := innerNegativeCore d z
  let L := mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p
  let w := innerNegativeFixedCoreFrame d c x
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let v := innerNegativeSignedCoreFrame d c x σ
  have hupdate : (fun i => L (v i)) = Function.update (fun i => L (w i)) 0 (σ • L (w 0)) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp only [v, w, innerNegativeSignedCoreFrame, Function.update_self, map_smul]
    · simp only [v, w, innerNegativeSignedCoreFrame, Function.update_of_ne hi]
  have hdet : B.det (fun i => L (v i)) = σ * B.det (fun i => L (w i)) := by
    rw [hupdate]
    simp
  have hcols : (fun i => L (w i)) =
      (fun i => fderiv ℝ (innerNegativeCoordinates d a ∘ (extChartAt Completion.ambientEndModel c).symm) x
        (CompletionAmbientSmoothAtlas.productToModel4.symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
    funext i
    exact inner_fixed_core_frame_coordinates d a c x hx i
  change globalOrientationCoefficient d a (innerNegativeCoordinates d a z) * B.det (fun i => L (v i)) = _
  rw [hdet, hcols]
  simp only [innerNegativeFixedWeightedCoefficient]
  ring

/-- Original chart changes preserve the sign of the fixed-coordinate
weighted Jacobian; this applies to both choices of sign. -/
private theorem inner_negative_fixed_sign_coherent
    (a b : GlobalBlowupPieces d) (c : NegativeSeam d) (x : Model 3 × ℝ)
    (σ : ℝ) (ha : x ∈ innerNegativeFixedDomain d a c) (hb : x ∈ innerNegativeFixedDomain d b c)
    (hpos : 0 < σ * innerNegativeFixedWeightedCoefficient d a c x) : 0 < σ * innerNegativeFixedWeightedCoefficient d b c x := by
  let p : GlobalBlowup d := innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x)
  let v := innerNegativeSignedCoreFrame d c x σ
  have hv : Completion.PositiveAmbientFrame d p v :=
    inner_negative_signed_frame_positive d a c x σ ha hpos
  have hbpos := positive_frame_in_every_original_chart d p v hv b hb.2
  rw [inner_negative_signed_frame_weighted_value d b c x σ hb] at hbpos
  exact hbpos

/-- The actual positive-sign locus, using all original global charts so that
no chosen chart must cover a whole collar interval. -/
private def outerNegativeSignRegion (c : NegativeSeam d) (σ : ℝ) : Set (Model 3 × ℝ) :=
  ⋃ a : GlobalBlowupPieces d,
    outerNegativeFixedDomain d a c ∩ (fun x => σ * outerNegativeFixedWeightedCoefficient d a c x) ⁻¹' Set.Ioi 0

private theorem outer_negative_sign_region_open (c : NegativeSeam d) (σ : ℝ) :
    IsOpen (outerNegativeSignRegion d c σ) := by
  apply isOpen_iUnion
  intro a
  exact (continuousOn_const.mul (outer_negative_fixed_weighted_continuous d a c)).isOpen_inter_preimage
    (outer_negative_fixed_domain_open d a c) isOpen_Ioi

/-- Opposite signs cannot occur in different original charts at the same
fixed product-coordinate point. -/
private theorem outer_negative_sign_regions_disjoint (c : NegativeSeam d) (σ : ℝ) :
    Disjoint (outerNegativeSignRegion d c σ) (outerNegativeSignRegion d c (-σ)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hy
  have hp := outer_negative_fixed_sign_coherent d a b c x σ ha.1 hb.1 ha.2
  have hn : 0 < -σ * outerNegativeFixedWeightedCoefficient d b c x := hb.2
  linarith

/-- Since the original atlas covers and its weighted Jacobian never vanishes,
the two sign regions cover the whole actual negative chart target. -/
private theorem outer_negative_sign_regions_cover (c : NegativeSeam d) (σ : ℝ) (hσ : σ ≠ 0) :
    (extChartAt Completion.ambientEndModel c).target ⊆
      outerNegativeSignRegion d c σ ∪ outerNegativeSignRegion d c (-σ) := by
  intro x hx
  let p : GlobalBlowup d := outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x)
  obtain ⟨a, ha⟩ := (original_atlas_applied d).1 p
  have hdomain : x ∈ outerNegativeFixedDomain d a c := ⟨hx, ha⟩
  have hn := outer_negative_fixed_weighted_ne_zero d a c x hdomain
  rcases lt_or_gt_of_ne (mul_ne_zero hσ hn) with hneg | hpos
  · right
    apply Set.mem_iUnion.mpr
    refine ⟨a, hdomain, ?_⟩
    change 0 < -σ * outerNegativeFixedWeightedCoefficient d a c x
    nlinarith
  · left
    exact Set.mem_iUnion.mpr ⟨a, hdomain, hpos⟩

/-- The actual positive-sign locus, using all original global charts so that
no chosen chart must cover a whole collar interval. -/
private def innerNegativeSignRegion (c : NegativeSeam d) (σ : ℝ) : Set (Model 3 × ℝ) :=
  ⋃ a : GlobalBlowupPieces d,
    innerNegativeFixedDomain d a c ∩ (fun x => σ * innerNegativeFixedWeightedCoefficient d a c x) ⁻¹' Set.Ioi 0

private theorem inner_negative_sign_region_open (c : NegativeSeam d) (σ : ℝ) :
    IsOpen (innerNegativeSignRegion d c σ) := by
  apply isOpen_iUnion
  intro a
  exact (continuousOn_const.mul (inner_negative_fixed_weighted_continuous d a c)).isOpen_inter_preimage
    (inner_negative_fixed_domain_open d a c) isOpen_Ioi

/-- Opposite signs cannot occur in different original charts at the same
fixed product-coordinate point. -/
private theorem inner_negative_sign_regions_disjoint (c : NegativeSeam d) (σ : ℝ) :
    Disjoint (innerNegativeSignRegion d c σ) (innerNegativeSignRegion d c (-σ)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hy
  have hp := inner_negative_fixed_sign_coherent d a b c x σ ha.1 hb.1 ha.2
  have hn : 0 < -σ * innerNegativeFixedWeightedCoefficient d b c x := hb.2
  linarith

/-- Since the original atlas covers and its weighted Jacobian never vanishes,
the two sign regions cover the whole actual negative chart target. -/
private theorem inner_negative_sign_regions_cover (c : NegativeSeam d) (σ : ℝ) (hσ : σ ≠ 0) :
    (extChartAt Completion.ambientEndModel c).target ⊆
      innerNegativeSignRegion d c σ ∪ innerNegativeSignRegion d c (-σ) := by
  intro x hx
  let p : GlobalBlowup d := innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x)
  obtain ⟨a, ha⟩ := (original_atlas_applied d).1 p
  have hdomain : x ∈ innerNegativeFixedDomain d a c := ⟨hx, ha⟩
  have hn := inner_negative_fixed_weighted_ne_zero d a c x hdomain
  rcases lt_or_gt_of_ne (mul_ne_zero hσ hn) with hneg | hpos
  · right
    apply Set.mem_iUnion.mpr
    refine ⟨a, hdomain, ?_⟩
    change 0 < -σ * innerNegativeFixedWeightedCoefficient d a c x
    nlinarith
  · left
    exact Set.mem_iUnion.mpr ⟨a, hdomain, hpos⟩

/-- An actual angular point and negative real time as a point of the
original negative seam. -/
private def negativeVerticalPoint (r : UnitS3) (t : ℝ)
    (ht : t ∈ Set.Ioo (-globalCollarWidth d) 0) : NegativeSeam d :=
  ⟨(r, ⟨t, ht.1⟩), ht.2⟩

private theorem negative_fixed_vertical_source (s r : UnitS3)
    (hr : r ∈ (chartAt (Model 3) s).source) (t : ℝ)
    (ht : t ∈ Set.Ioo (-globalCollarWidth d) 0) :
    negativeVerticalPoint d r t ht ∈
      (extChartAt Completion.ambientEndModel (negativeSamplePoint d s)).source := by
  have hn := native_sample_chart_source d s r ⟨t, ht.1⟩ hr
  rw [extChartAt_source]
  change negativeVerticalPoint d r t ht ∈
    ((chartAt (ModelProd (Model 3) ℝ) (negativeSamplePoint d s).val).subtypeRestr
      (⟨negativeSamplePoint d s⟩ : Nonempty (negativeSeamOpen d))).source
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  change (r, ⟨t, ht.1⟩) ∈ (chartAt (ModelProd (Model 3) ℝ) (s, seamSampleTime d)).source
  exact hn

private theorem negative_fixed_vertical_apply (s r : UnitS3) (t : ℝ)
    (ht : t ∈ Set.Ioo (-globalCollarWidth d) 0) :
    extChartAt Completion.ambientEndModel (negativeSamplePoint d s) (negativeVerticalPoint d r t ht) =
      (chartAt (Model 3) s r, t) := by
  rw [negative_extChart_eq_native d, native_seam_chart_apply d]
  rfl

/-- On a fixed angular chart, the whole original negative time interval is
inside the same actual negative-seam extChart target. -/
private theorem negative_fixed_vertical_target (s r : UnitS3)
    (hr : r ∈ (chartAt (Model 3) s).source) (t : ℝ)
    (ht : t ∈ Set.Ioo (-globalCollarWidth d) 0) :
    (chartAt (Model 3) s r, t) ∈
      (extChartAt Completion.ambientEndModel (negativeSamplePoint d s)).target := by
  let τ : Completion.SeamTime d := ⟨t, ht.1⟩
  let z : NegativeSeam d := ⟨(r, τ), ht.2⟩
  let c := negativeSamplePoint d s
  have hn := native_sample_chart_source d s r τ hr
  have hz : z ∈ (extChartAt Completion.ambientEndModel c).source := by
    exact negative_fixed_vertical_source d s r hr t ht
  have htarget := (extChartAt Completion.ambientEndModel c).map_source hz
  rw [negative_extChart_eq_native d c z, native_seam_chart_apply d] at htarget
  simpa [c, z, τ, negativeSamplePoint] using htarget

/-- The sign chosen on the original reference slice remains valid on the
entire negative time interval, even if the original atlas chart changes. -/
private theorem outer_negative_sign_extends_all_negative_time
    (s r : UnitS3) (hr : r ∈ (chartAt (Model 3) s).source) (σ : ℝ) (hσ : σ ≠ 0)
    (hsample : (chartAt (Model 3) s r, (seamSampleTime d : ℝ)) ∈
      outerNegativeSignRegion d (negativeSamplePoint d s) σ) :
    ∀ t ∈ Set.Ioo (-globalCollarWidth d) 0,
      (chartAt (Model 3) s r, t) ∈ outerNegativeSignRegion d (negativeSamplePoint d s) σ := by
  let c := negativeSamplePoint d s
  let g : ℝ → Model 3 × ℝ := fun t => (chartAt (Model 3) s r, t)
  let S := g '' Set.Ioo (-globalCollarWidth d) 0
  have hS : IsPreconnected S := isPreconnected_Ioo.image g (continuous_const.prodMk continuous_id).continuousOn
  have hcover : S ⊆ outerNegativeSignRegion d c σ ∪ outerNegativeSignRegion d c (-σ) := by
    rintro x ⟨t, ht, rfl⟩
    exact outer_negative_sign_regions_cover d c σ hσ (negative_fixed_vertical_target d s r hr t ht)
  have hsamplemem : (S ∩ outerNegativeSignRegion d c σ).Nonempty := by
    refine ⟨g (seamSampleTime d : ℝ), ?_, hsample⟩
    exact ⟨(seamSampleTime d : ℝ), ⟨(seamSampleTime d).property, seamSampleTime_negative d⟩, rfl⟩
  have hall := hS.subset_left_of_subset_union
    (outer_negative_sign_region_open d c σ) (outer_negative_sign_region_open d c (-σ))
    (outer_negative_sign_regions_disjoint d c σ) hcover hsamplemem
  intro t ht
  exact hall ⟨t, ht, rfl⟩

/-- The sign chosen on the original reference slice remains valid on the
entire negative time interval, even if the original atlas chart changes. -/
private theorem inner_negative_sign_extends_all_negative_time
    (s r : UnitS3) (hr : r ∈ (chartAt (Model 3) s).source) (σ : ℝ) (hσ : σ ≠ 0)
    (hsample : (chartAt (Model 3) s r, (seamSampleTime d : ℝ)) ∈
      innerNegativeSignRegion d (negativeSamplePoint d s) σ) :
    ∀ t ∈ Set.Ioo (-globalCollarWidth d) 0,
      (chartAt (Model 3) s r, t) ∈ innerNegativeSignRegion d (negativeSamplePoint d s) σ := by
  let c := negativeSamplePoint d s
  let g : ℝ → Model 3 × ℝ := fun t => (chartAt (Model 3) s r, t)
  let S := g '' Set.Ioo (-globalCollarWidth d) 0
  have hS : IsPreconnected S := isPreconnected_Ioo.image g (continuous_const.prodMk continuous_id).continuousOn
  have hcover : S ⊆ innerNegativeSignRegion d c σ ∪ innerNegativeSignRegion d c (-σ) := by
    rintro x ⟨t, ht, rfl⟩
    exact inner_negative_sign_regions_cover d c σ hσ (negative_fixed_vertical_target d s r hr t ht)
  have hsamplemem : (S ∩ innerNegativeSignRegion d c σ).Nonempty := by
    refine ⟨g (seamSampleTime d : ℝ), ?_, hsample⟩
    exact ⟨(seamSampleTime d : ℝ), ⟨(seamSampleTime d).property, seamSampleTime_negative d⟩, rfl⟩
  have hall := hS.subset_left_of_subset_union
    (inner_negative_sign_region_open d c σ) (inner_negative_sign_region_open d c (-σ))
    (inner_negative_sign_regions_disjoint d c σ) hcover hsamplemem
  intro t ht
  exact hall ⟨t, ht, rfl⟩

end NegativeSeamTransport

attribute [local instance] negativeSeam_chartedSpace negativeSeam_manifold

/-- At the actual outer reference slice, the selected signed quotient form
and any valid original chart form lie on the same positive ray. -/
private theorem outer_sample_forms_positive_proportional {K : Representative}
    (d : ImmersedDisk K) (s : UnitS3) (a : GlobalBlowupPieces d)
    (ha : (outerSampleCore d s : GlobalBlowup d) ∈ (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (outerSampleCore d s).val
    ∃ k : ℝ, 0 < k ∧
      completionChartForm d (outerSampleSign d s) (CompletionAmbientSmoothAtlas.outerSeamChart d (s, seamSampleTime d))
        (Completion.ambientCore d p) = k • pushedCoreChartForm d a p := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let p := (outerSampleCore d s).val
  let v := selectedOriginalPositiveFrame d p
  have hα := outer_sample_chart_form_positive d s
  have hβ := pushedCoreChartForm_positive_every_original_frame d p v
    (selectedOriginalPositiveFrame_positive d p) a ha
  exact topForms_positive_proportional _ _ _ hα hβ

/-- At the actual inner reference slice, the selected signed quotient form
and any valid original chart form lie on the same positive ray. -/
private theorem inner_sample_forms_positive_proportional {K : Representative}
    (d : ImmersedDisk K) (s : UnitS3) (a : GlobalBlowupPieces d)
    (ha : (innerSampleCore d s : GlobalBlowup d) ∈ (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (innerSampleCore d s).val
    ∃ k : ℝ, 0 < k ∧
      completionChartForm d (innerSampleSign d s) (CompletionAmbientSmoothAtlas.innerSeamChart d (s, seamSampleTime d))
        (Completion.ambientCore d p) = k • pushedCoreChartForm d a p := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let p := (innerSampleCore d s).val
  let v := selectedOriginalPositiveFrame d p
  have hα := inner_sample_chart_form_positive d s
  have hβ := pushedCoreChartForm_positive_every_original_frame d p v
    (selectedOriginalPositiveFrame_positive d p) a ha
  exact topForms_positive_proportional _ _ _ hα hβ

/-- Actual completion chart transition derivative acting on a tangent
vector: the target chart derivative is the transition derivative applied to
the source chart derivative. -/
private theorem completion_chart_transition_derivative_on_vector {K : Representative}
    (d : ImmersedDisk K) (q : Completion.Ambient d)
    (a b : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    a ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    b ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    q ∈ a.source → q ∈ b.source → ∀ v : TangentSpace (𝓡 4) q,
      mvfderiv (𝓡 4) (b.extend (𝓡 4)) q v =
        fderiv ℝ (a.symm ≫ₕ b) (a q) (mvfderiv (𝓡 4) (a.extend (𝓡 4)) q v) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro hma hmb ha hb v
  have hma1 : a ∈ IsManifold.maximalAtlas (𝓡 4) 1 (Completion.Ambient d) :=
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓡 4) (by simp)) hma
  have hmb1 : b ∈ IsManifold.maximalAtlas (𝓡 4) 1 (Completion.Ambient d) :=
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓡 4) (by simp)) hmb
  let x := (a.extend (𝓡 4)) q
  have hsource : q ∈ (a.extend (𝓡 4)).source := by simpa [OpenPartialHomeomorph.extend_source] using ha
  have htarget : x ∈ (a.extend (𝓡 4)).target := (a.extend (𝓡 4)).map_source hsource
  have hleft : (a.extend (𝓡 4)).symm x = q := (a.extend (𝓡 4)).left_inv hsource
  have hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 4) (b.extend (𝓡 4))
      ((a.extend (𝓡 4)).symm x) := by rw [hleft]; exact b.mdifferentiableAt_extend hmb1 hb
  have hf := mdifferentiableWithinAt_extend_symm hma1 htarget
  have hu := (𝓡 4).uniqueMDiffOn x (a.extend_target_subset_range htarget)
  have hcomp := mvfderiv_comp_mfderivWithin x hg hf hu
  rw [mvfderivWithin_eq_fderivWithin] at hcomp
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  have hback : (mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4)
      (a.extend (𝓡 4)).symm (range (𝓡 4)) x)
      (e.symm (mvfderiv (𝓡 4) (a.extend (𝓡 4)) q v)) = v := by
    have h := congrArg (fun T => T v) (mfderivWithin_extend_symm_comp_mfderiv_extend' hma1 ha)
    change (mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4)
      (a.extend (𝓡 4)).symm (range (𝓡 4)) x)
      ((mfderiv (𝓡 4) 𝓘(ℝ, Model 4) (a.extend (𝓡 4)) q) v) = v at h
    have hv : e.symm (mvfderiv (𝓡 4) (a.extend (𝓡 4)) q v) =
        (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) (a.extend (𝓡 4)) q) v := by
      change e.symm (e ((mfderiv (𝓡 4) 𝓘(ℝ, Model 4) (a.extend (𝓡 4)) q) v)) = _
      exact e.symm_apply_apply _
    rw [hv]
    exact h
  have heval := congrArg (fun T => T (e.symm (mvfderiv (𝓡 4) (a.extend (𝓡 4)) q v))) hcomp
  simp only [ContinuousLinearMap.comp_apply] at heval
  rw [hback, hleft] at heval
  have hcancel := e.apply_symm_apply (mvfderiv (𝓡 4) (a.extend (𝓡 4)) q v)
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
    (e.symm (mvfderiv (𝓡 4) (a.extend (𝓡 4)) q v)) = _ at hcancel
  rw [hcancel] at heval
  simpa [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ,
    ContinuousLinearMap.comp_apply, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.trans_apply,
    mvfderiv, e, x, hleft, hback, Function.comp_def] using heval.symm

/-- Any actual signed completion chart has a positive tangent frame, built
from the inverse chart differential and an ordered model basis. -/
private theorem completionChartForm_positive_frame {K : Representative} (d : ImmersedDisk K)
    (q : Completion.Ambient d) (chart : OpenPartialHomeomorph (Completion.Ambient d) (Model 4))
    (c : ℝ) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    chart ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) → q ∈ chart.source →
    ∃ v : Fin 4 → TangentSpace (𝓡 4) q, 0 < completionChartForm d c chart q v := by
  classical
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro hm hq
  have hm1 : chart ∈ IsManifold.maximalAtlas (𝓡 4) 1 (Completion.Ambient d) :=
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓡 4) (by simp)) hm
  let f := chart.extend (𝓡 4)
  let L := mfderiv (𝓡 4) 𝓘(ℝ, Model 4) f q
  have hL : L.IsInvertible := isInvertible_mfderiv_extend hm1 hq
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (f q)
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let z : Fin 4 → Model 4 := Function.update b 0 (coefficientSign c • b 0)
  let v : Fin 4 → TangentSpace (𝓡 4) q := fun i => L.inverse (e.symm (z i))
  have hz : (fun i => mvfderiv (𝓡 4) f q (v i)) = z := by
    funext i
    simp [mvfderiv, v, L, hL.self_apply_inverse, e, ContinuousLinearMap.comp_apply]
  have hd : b.det z = coefficientSign c := by simp [z, Basis.det_self]
  refine ⟨v, ?_⟩
  rw [completionChartForm_apply]
  change 0 < coefficientSign c * b.det (fun i => mvfderiv (𝓡 4) f q (v i))
  rw [hz, hd]
  by_cases hc : 0 < c <;> simp [coefficientSign, hc]

/-- A positive signed transition determinant identifies actual signed
completion chart forms up to a positive scalar. -/
private theorem completionChartForms_same_ray_of_signed_transition {K : Representative}
    (d : ImmersedDisk K) (q : Completion.Ambient d)
    (a b : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) (ca cb : ℝ) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    a ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    b ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    q ∈ a.source → q ∈ b.source →
    0 < coefficientSign ca * coefficientSign cb * LinearMap.det (fderiv ℝ (a.symm ≫ₕ b) (a q)).toLinearMap →
    ∃ k : ℝ, 0 < k ∧ completionChartForm d ca a q = k • completionChartForm d cb b q := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro hma hmb ha hb hj
  obtain ⟨v, hv⟩ := completionChartForm_positive_frame d q a ca hma ha
  let J := fderiv ℝ (a.symm ≫ₕ b) (a q)
  let va : Fin 4 → Model 4 := fun i => mvfderiv (𝓡 4) (a.extend (𝓡 4)) q (v i)
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hframe : 0 < coefficientSign ca * B.det va := by
    simpa only [completionChartForm_apply] using hv
  have hcoords : (fun i => mvfderiv (𝓡 4) (b.extend (𝓡 4)) q (v i)) = J.toLinearMap ∘ va := by
    funext i
    exact completion_chart_transition_derivative_on_vector d q a b hma hmb ha hb (v i)
  have hdet : B.det (fun i => mvfderiv (𝓡 4) (b.extend (𝓡 4)) q (v i)) =
      LinearMap.det J.toLinearMap * B.det va := by rw [hcoords, B.det_comp]
  have hca : coefficientSign ca ≠ 0 := by
    by_cases hc : 0 < ca <;> simp [coefficientSign, hc]
  have hpositive : 0 < completionChartForm d cb b q v := by
    rw [completionChartForm_apply, hdet]
    exact weighted_overlap_preserves_positive _ _ _ _ hca hframe hj
  exact topForms_positive_proportional _ _ _ hv hpositive

/-- Conversely, if two actual signed chart forms share a positive ray at
an overlap point then the signed determinant of their actual transition is
positive. -/
private theorem completion_positive_ray_implies_signed_transition {K : Representative}
    (d : ImmersedDisk K) (q : Completion.Ambient d)
    (a b : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) (ca cb : ℝ) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    a ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    b ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    q ∈ a.source → q ∈ b.source →
    (∃ k : ℝ, 0 < k ∧ completionChartForm d ca a q = k • completionChartForm d cb b q) →
    0 < coefficientSign ca * coefficientSign cb * LinearMap.det (fderiv ℝ (a.symm ≫ₕ b) (a q)).toLinearMap := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro hma hmb ha hb ⟨k, hk, heq⟩
  obtain ⟨v, hv⟩ := completionChartForm_positive_frame d q a ca hma ha
  have hbpos : 0 < completionChartForm d cb b q v := by
    have h := congrArg (fun form => form v) heq
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h
    have : 0 < k * completionChartForm d cb b q v := by rw [← h]; exact hv
    exact (mul_pos_iff_of_pos_left hk).mp this
  let J := fderiv ℝ (a.symm ≫ₕ b) (a q)
  let va : Fin 4 → Model 4 := fun i => mvfderiv (𝓡 4) (a.extend (𝓡 4)) q (v i)
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hframe : 0 < coefficientSign ca * B.det va := by simpa only [completionChartForm_apply] using hv
  have hcoords : (fun i => mvfderiv (𝓡 4) (b.extend (𝓡 4)) q (v i)) = J.toLinearMap ∘ va := by
    funext i
    exact completion_chart_transition_derivative_on_vector d q a b hma hmb ha hb (v i)
  have hdet : B.det (fun i => mvfderiv (𝓡 4) (b.extend (𝓡 4)) q (v i)) =
      LinearMap.det J.toLinearMap * B.det va := by rw [hcoords, B.det_comp]
  have hbframe : 0 < coefficientSign cb * (LinearMap.det J.toLinearMap * B.det va) := by
    rw [completionChartForm_apply] at hbpos
    change 0 < coefficientSign cb * B.det
      (fun i => mvfderiv (𝓡 4) (b.extend (𝓡 4)) q (v i)) at hbpos
    rw [hdet] at hbpos
    exact hbpos
  have hnonzero : B.det va ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hframe
    exact (lt_irrefl (0 : ℝ)) hframe
  have hsquare : 0 < B.det va * B.det va := mul_self_pos.mpr hnonzero
  have hprod : 0 < (B.det va * B.det va) *
      (coefficientSign ca * coefficientSign cb * LinearMap.det J.toLinearMap) := by
    have h := mul_pos hframe hbframe
    convert h using 1 <;> ring
  exact (mul_pos_iff_of_pos_left hsquare).mp hprod

/-- If two actual outer B79 sample-centred chart forms share a positive
ray on the original negative slice, they share it at the same angular point
for every original seam time, including zero and the full positive end. -/
private theorem outer_positive_ray_extends_full_time {K : Representative}
    (d : ImmersedDisk K) (a b s : UnitS3) (ca cb : ℝ)
    (ha : s ∈ (chartAt (Model 3) a).source) (hb : s ∈ (chartAt (Model 3) b).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let e := CompletionAmbientSmoothAtlas.outerSeamChart d (a, seamSampleTime d)
    let f := CompletionAmbientSmoothAtlas.outerSeamChart d (b, seamSampleTime d)
    let q0 := Completion.outerSeam d (s, seamSampleTime d)
    (∃ k : ℝ, 0 < k ∧ completionChartForm d ca e q0 = k • completionChartForm d cb f q0) →
    ∀ t : Completion.SeamTime d,
      let q := Completion.outerSeam d (s, t)
      ∃ k : ℝ, 0 < k ∧ completionChartForm d ca e q = k • completionChartForm d cb f q := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let e := CompletionAmbientSmoothAtlas.outerSeamChart d (a, seamSampleTime d)
  let f := CompletionAmbientSmoothAtlas.outerSeamChart d (b, seamSampleTime d)
  let q0 := Completion.outerSeam d (s, seamSampleTime d)
  intro hsample t
  let q := Completion.outerSeam d (s, t)
  have hma := A.outer_charts (a, seamSampleTime d)
  have hmb := A.outer_charts (b, seamSampleTime d)
  have hea0 : q0 ∈ e.source := outer_sample_chart_covers_full_time d a s (seamSampleTime d) ha
  have heb0 : q0 ∈ f.source := outer_sample_chart_covers_full_time d b s (seamSampleTime d) hb
  have hea : q ∈ e.source := outer_sample_chart_covers_full_time d a s t ha
  have heb : q ∈ f.source := outer_sample_chart_covers_full_time d b s t hb
  have hj0 := completion_positive_ray_implies_signed_transition d q0 e f ca cb hma hmb hea0 heb0 hsample
  have ht := outer_seam_jacobian_at d a b s t ha hb
  have h0 := outer_seam_jacobian_at d a b s (seamSampleTime d) ha hb
  have hdet : LinearMap.det (fderiv ℝ (e.symm ≫ₕ f) (e q)).toLinearMap =
      LinearMap.det (fderiv ℝ (e.symm ≫ₕ f) (e q0)).toLinearMap := ht.trans h0.symm
  have hj : 0 < coefficientSign ca * coefficientSign cb *
      LinearMap.det (fderiv ℝ (e.symm ≫ₕ f) (e q)).toLinearMap := by
    rw [hdet]
    exact hj0
  exact completionChartForms_same_ray_of_signed_transition d q e f ca cb hma hmb hea heb hj

/-- If two actual inner B79 sample-centred chart forms share a positive
ray on the original negative slice, they share it at the same angular point
for every original seam time, including zero and the full positive end. -/
private theorem inner_positive_ray_extends_full_time {K : Representative}
    (d : ImmersedDisk K) (a b s : UnitS3) (ca cb : ℝ)
    (ha : s ∈ (chartAt (Model 3) a).source) (hb : s ∈ (chartAt (Model 3) b).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let e := CompletionAmbientSmoothAtlas.innerSeamChart d (a, seamSampleTime d)
    let f := CompletionAmbientSmoothAtlas.innerSeamChart d (b, seamSampleTime d)
    let q0 := Completion.innerSeam d (s, seamSampleTime d)
    (∃ k : ℝ, 0 < k ∧ completionChartForm d ca e q0 = k • completionChartForm d cb f q0) →
    ∀ t : Completion.SeamTime d,
      let q := Completion.innerSeam d (s, t)
      ∃ k : ℝ, 0 < k ∧ completionChartForm d ca e q = k • completionChartForm d cb f q := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let e := CompletionAmbientSmoothAtlas.innerSeamChart d (a, seamSampleTime d)
  let f := CompletionAmbientSmoothAtlas.innerSeamChart d (b, seamSampleTime d)
  let q0 := Completion.innerSeam d (s, seamSampleTime d)
  intro hsample t
  let q := Completion.innerSeam d (s, t)
  have hma := A.inner_charts (a, seamSampleTime d)
  have hmb := A.inner_charts (b, seamSampleTime d)
  have hea0 : q0 ∈ e.source := inner_sample_chart_covers_full_time d a s (seamSampleTime d) ha
  have heb0 : q0 ∈ f.source := inner_sample_chart_covers_full_time d b s (seamSampleTime d) hb
  have hea : q ∈ e.source := inner_sample_chart_covers_full_time d a s t ha
  have heb : q ∈ f.source := inner_sample_chart_covers_full_time d b s t hb
  have hj0 := completion_positive_ray_implies_signed_transition d q0 e f ca cb hma hmb hea0 heb0 hsample
  have ht := inner_seam_jacobian_at d a b s t ha hb
  have h0 := inner_seam_jacobian_at d a b s (seamSampleTime d) ha hb
  have hdet : LinearMap.det (fderiv ℝ (e.symm ≫ₕ f) (e q)).toLinearMap =
      LinearMap.det (fderiv ℝ (e.symm ≫ₕ f) (e q0)).toLinearMap := ht.trans h0.symm
  have hj : 0 < coefficientSign ca * coefficientSign cb *
      LinearMap.det (fderiv ℝ (e.symm ≫ₕ f) (e q)).toLinearMap := by
    rw [hdet]
    exact hj0
  exact completionChartForms_same_ray_of_signed_transition d q e f ca cb hma hmb hea heb hj

/-- Two actually constructed outer positive angular patches have the same
positive ray on every seam time over their angular overlap. -/
private theorem outer_constructed_patches_overlap_full_time {K : Representative}
    (d : ImmersedDisk K) (P Q : OuterPositivePatch d) (r : UnitS3)
    (hrP : r ∈ P.angular) (hrQ : r ∈ Q.angular) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∀ t : Completion.SeamTime d,
      let q := Completion.outerSeam d (r, t)
      ∃ k : ℝ, 0 < k ∧
        completionChartForm d P.sign (CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d)) q =
          k • completionChartForm d Q.sign (CompletionAmbientSmoothAtlas.outerSeamChart d (Q.centre, seamSampleTime d)) q := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let p := (outerSampleCore d r).val
  let v := selectedOriginalPositiveFrame d p
  let u : Fin 4 → TangentSpace (𝓡 4) (Completion.ambientCore d p) :=
    fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)
  obtain ⟨ha, _, k, hk, hP⟩ := P.sample_ray r hrP
  obtain ⟨hb, _, l, hl, hQ⟩ := Q.sample_ray r hrQ
  have hα0 := pushedCoreChartForm_positive_every_original_frame d p v
    (selectedOriginalPositiveFrame_positive d p) P.original ha
  have hβ0 := pushedCoreChartForm_positive_every_original_frame d p v
    (selectedOriginalPositiveFrame_positive d p) Q.original hb
  have hα : 0 < completionChartForm d P.sign (CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d))
      (Completion.ambientCore d p) u := by
    rw [hP]
    simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using mul_pos hk hα0
  have hβ : 0 < completionChartForm d Q.sign (CompletionAmbientSmoothAtlas.outerSeamChart d (Q.centre, seamSampleTime d))
      (Completion.ambientCore d p) u := by
    rw [hQ]
    simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using mul_pos hl hβ0
  have hsample0 := topForms_positive_proportional _ _ _ hα hβ
  have hsample : ∃ k : ℝ, 0 < k ∧
      completionChartForm d P.sign (CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d))
        (Completion.outerSeam d (r, seamSampleTime d)) =
      k • completionChartForm d Q.sign (CompletionAmbientSmoothAtlas.outerSeamChart d (Q.centre, seamSampleTime d))
        (Completion.outerSeam d (r, seamSampleTime d)) := by
    rw [← outer_sample_identification d r]
    exact hsample0
  exact outer_positive_ray_extends_full_time d P.centre Q.centre r P.sign Q.sign
    (P.angular_in_chart hrP) (Q.angular_in_chart hrQ) hsample

/-- Two actually constructed inner positive angular patches have the same
positive ray on every seam time over their angular overlap. -/
private theorem inner_constructed_patches_overlap_full_time {K : Representative}
    (d : ImmersedDisk K) (P Q : InnerPositivePatch d) (r : UnitS3)
    (hrP : r ∈ P.angular) (hrQ : r ∈ Q.angular) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∀ t : Completion.SeamTime d,
      let q := Completion.innerSeam d (r, t)
      ∃ k : ℝ, 0 < k ∧
        completionChartForm d P.sign (CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d)) q =
          k • completionChartForm d Q.sign (CompletionAmbientSmoothAtlas.innerSeamChart d (Q.centre, seamSampleTime d)) q := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let p := (innerSampleCore d r).val
  let v := selectedOriginalPositiveFrame d p
  let u : Fin 4 → TangentSpace (𝓡 4) (Completion.ambientCore d p) :=
    fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)
  obtain ⟨ha, _, k, hk, hP⟩ := P.sample_ray r hrP
  obtain ⟨hb, _, l, hl, hQ⟩ := Q.sample_ray r hrQ
  have hα0 := pushedCoreChartForm_positive_every_original_frame d p v
    (selectedOriginalPositiveFrame_positive d p) P.original ha
  have hβ0 := pushedCoreChartForm_positive_every_original_frame d p v
    (selectedOriginalPositiveFrame_positive d p) Q.original hb
  have hα : 0 < completionChartForm d P.sign (CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d))
      (Completion.ambientCore d p) u := by
    rw [hP]
    simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using mul_pos hk hα0
  have hβ : 0 < completionChartForm d Q.sign (CompletionAmbientSmoothAtlas.innerSeamChart d (Q.centre, seamSampleTime d))
      (Completion.ambientCore d p) u := by
    rw [hQ]
    simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using mul_pos hl hβ0
  have hsample0 := topForms_positive_proportional _ _ _ hα hβ
  have hsample : ∃ k : ℝ, 0 < k ∧
      completionChartForm d P.sign (CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d))
        (Completion.innerSeam d (r, seamSampleTime d)) =
      k • completionChartForm d Q.sign (CompletionAmbientSmoothAtlas.innerSeamChart d (Q.centre, seamSampleTime d))
        (Completion.innerSeam d (r, seamSampleTime d)) := by
    rw [← inner_sample_identification d r]
    exact hsample0
  exact inner_positive_ray_extends_full_time d P.centre Q.centre r P.sign Q.sign
    (P.angular_in_chart hrP) (Q.angular_in_chart hrQ) hsample

open KnotHolonomy.ProofExecution20261113.CompletionAttachTopology

section ActualSeamDisjointness
variable {K : Representative} (d : ImmersedDisk K)

/-- Exact quotient normal form, specialized to a core/end comparison. -/
private theorem core_eq_end_iff {M : Type} [TopologicalSpace M] (A : Set M)
    (x : M) (p : A × Completion.EndTime) :
    Completion.core A x = Completion.endMap A p ↔
      x = p.1.val ∧ p.2 = Completion.endTimeZero := by
  constructor
  · intro h
    rcases (seamSetoid_iff M A _ _).mp (Quotient.exact h) with h | h | h
    · cases h
    · rcases h with ⟨a, ha, hp⟩
      have hx : x = a.val := Sum.inl.inj ha
      have hp' : p = (a, Completion.endTimeZero) := Sum.inr.inj hp
      subst p
      exact ⟨hx, rfl⟩
    · rcases h with ⟨a, ha, _⟩; cases ha
  · rintro ⟨hx, ht⟩
    rcases p with ⟨a, t⟩
    dsimp at hx ht
    subst x; subst t
    exact Completion.core_eq_end_zero A a

private theorem end_eq_end_iff {M : Type} [TopologicalSpace M] (A : Set M)
    (x y : A × Completion.EndTime) :
    Completion.endMap A x = Completion.endMap A y ↔ x = y := by
  constructor
  · intro h
    rcases (seamSetoid_iff M A _ _).mp (Quotient.exact h) with h | h | h
    · exact Sum.inr.inj h
    · rcases h with ⟨a, hleft, hright⟩; cases hleft
    · rcases h with ⟨a, hleft, hright⟩; cases hleft
  · rintro rfl; rfl
/-- Opposite signed seam images are disjoint, including the two zero slices. -/
private theorem seam_ranges_disjoint :
    Disjoint (range (Completion.outerSeam d)) (range (Completion.innerSeam d)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hab⟩
  by_cases ha : (a.2 : ℝ) ≤ 0
  · by_cases hb : (b.2 : ℝ) ≤ 0
    · simp only [Completion.outerSeam, dif_pos ha, Completion.innerSeam, dif_pos hb] at hab
      have he := ((completion_core_embeddings d).1.injective hab)
      exact (Set.disjoint_left.mp (global_collar_ranges_disjoint d))
        ⟨(a.1, Completion.compactSeamTime d a.2 ha), rfl⟩
        ⟨(b.1, Completion.compactSeamTime d b.2 hb), he⟩
    · simp only [Completion.outerSeam, dif_pos ha, Completion.innerSeam, dif_neg hb] at hab
      change Completion.endMap (Completion.AmbientBoundary d)
        (Completion.innerBoundary d b.1, ⟨(b.2 : ℝ), le_of_lt (lt_of_not_ge hb)⟩) =
        Completion.core (Completion.AmbientBoundary d)
          (globalOuterCollar d (a.1, Completion.compactSeamTime d a.2 ha)) at hab
      have ht := (core_eq_end_iff (Completion.AmbientBoundary d) _ _).mp hab.symm |>.2
      have ht' := congrArg Subtype.val ht
      exact (not_le_of_gt (lt_of_not_ge hb)) (by simpa [Completion.endTimeZero] using le_of_eq ht')
  · by_cases hb : (b.2 : ℝ) ≤ 0
    · simp only [Completion.outerSeam, dif_neg ha, Completion.innerSeam, dif_pos hb] at hab
      change Completion.core (Completion.AmbientBoundary d)
          (globalInnerCollar d (b.1, Completion.compactSeamTime d b.2 hb)) =
        Completion.endMap (Completion.AmbientBoundary d)
          (Completion.outerBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ha)⟩) at hab
      have ht := (core_eq_end_iff (Completion.AmbientBoundary d) _ _).mp hab |>.2
      have ht' := congrArg Subtype.val ht
      exact (not_le_of_gt (lt_of_not_ge ha)) (by simpa [Completion.endTimeZero] using le_of_eq ht')
    · simp only [Completion.outerSeam, dif_neg ha, Completion.innerSeam, dif_neg hb] at hab
      change Completion.endMap (Completion.AmbientBoundary d)
          (Completion.innerBoundary d b.1, ⟨(b.2 : ℝ), le_of_lt (lt_of_not_ge hb)⟩) =
        Completion.endMap (Completion.AmbientBoundary d)
          (Completion.outerBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ha)⟩) at hab
      have he := (end_eq_end_iff (Completion.AmbientBoundary d) _ _).mp hab
      have hs := congrArg (fun p : Completion.AmbientBoundary d × Completion.EndTime => p.1.val) he
      exact (Set.disjoint_left.mp (global_collar_ranges_disjoint d))
        ⟨(a.1, globalCollarTimeZero d), rfl⟩
        ⟨(b.1, globalCollarTimeZero d), hs⟩
end ActualSeamDisjointness

/-- The actual outer positive tube uses the original whole signed seam,
with no cutoff at zero or at any positive end time. -/
private def outerPositiveTube {K : Representative} (d : ImmersedDisk K)
    (P : OuterPositivePatch d) : Set (Completion.Ambient d) :=
  Completion.outerSeam d '' (P.angular ×ˢ (Set.univ : Set (Completion.SeamTime d)))

private theorem outer_positive_tube_open {K : Representative} (d : ImmersedDisk K)
    (P : OuterPositivePatch d) : IsOpen (outerPositiveTube d P) := by
  exact ((completion_seam_open_embeddings d).1.isOpenMap)
    _ (P.angular_open.prod isOpen_univ)

private theorem outer_positive_tube_contains {K : Representative} (d : ImmersedDisk K)
    (P : OuterPositivePatch d) (s : UnitS3) (t : Completion.SeamTime d)
    (hs : s ∈ P.angular) : Completion.outerSeam d (s, t) ∈ outerPositiveTube d P :=
  ⟨(s, t), ⟨hs, Set.mem_univ _⟩, rfl⟩

/-- For every actual point in two outer positive tubes, the two local
forms lie on the same positive ray. -/
private theorem outer_positive_tubes_overlap {K : Representative} (d : ImmersedDisk K)
    (P Q : OuterPositivePatch d) (q : Completion.Ambient d)
    (hp : q ∈ outerPositiveTube d P) (hq : q ∈ outerPositiveTube d Q) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∃ k : ℝ, 0 < k ∧
      completionChartForm d P.sign (CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d)) q =
        k • completionChartForm d Q.sign (CompletionAmbientSmoothAtlas.outerSeamChart d (Q.centre, seamSampleTime d)) q := by
  obtain ⟨⟨s, t⟩, ⟨hs, _⟩, rfl⟩ := hp
  obtain ⟨⟨s', t'⟩, ⟨hs', _⟩, heq⟩ := hq
  have hsame : (s', t') = (s, t) := ((completion_seam_open_embeddings d).1.injective heq)
  cases hsame
  exact outer_constructed_patches_overlap_full_time d P Q s hs hs' t

/-- The actual inner positive tube uses the original whole signed seam,
with no cutoff at zero or at any positive end time. -/
private def innerPositiveTube {K : Representative} (d : ImmersedDisk K)
    (P : InnerPositivePatch d) : Set (Completion.Ambient d) :=
  Completion.innerSeam d '' (P.angular ×ˢ (Set.univ : Set (Completion.SeamTime d)))

private theorem inner_positive_tube_open {K : Representative} (d : ImmersedDisk K)
    (P : InnerPositivePatch d) : IsOpen (innerPositiveTube d P) := by
  exact ((completion_seam_open_embeddings d).2.1.isOpenMap)
    _ (P.angular_open.prod isOpen_univ)

private theorem inner_positive_tube_contains {K : Representative} (d : ImmersedDisk K)
    (P : InnerPositivePatch d) (s : UnitS3) (t : Completion.SeamTime d)
    (hs : s ∈ P.angular) : Completion.innerSeam d (s, t) ∈ innerPositiveTube d P :=
  ⟨(s, t), ⟨hs, Set.mem_univ _⟩, rfl⟩

/-- For every actual point in two inner positive tubes, the two local
forms lie on the same positive ray. -/
private theorem inner_positive_tubes_overlap {K : Representative} (d : ImmersedDisk K)
    (P Q : InnerPositivePatch d) (q : Completion.Ambient d)
    (hp : q ∈ innerPositiveTube d P) (hq : q ∈ innerPositiveTube d Q) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∃ k : ℝ, 0 < k ∧
      completionChartForm d P.sign (CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d)) q =
        k • completionChartForm d Q.sign (CompletionAmbientSmoothAtlas.innerSeamChart d (Q.centre, seamSampleTime d)) q := by
  obtain ⟨⟨s, t⟩, ⟨hs, _⟩, rfl⟩ := hp
  obtain ⟨⟨s', t'⟩, ⟨hs', _⟩, heq⟩ := hq
  have hsame : (s', t') = (s, t) := ((completion_seam_open_embeddings d).2.1.injective heq)
  cases hsame
  exact inner_constructed_patches_overlap_full_time d P Q s hs hs' t

/-- The constructed outer positive tubes cover the entire actual seam. -/
private theorem outer_positive_tubes_cover {K : Representative} (d : ImmersedDisk K)
    (s : UnitS3) (t : Completion.SeamTime d) :
    ∃ P : OuterPositivePatch d, Completion.outerSeam d (s, t) ∈ outerPositiveTube d P := by
  obtain ⟨P, hP⟩ := outer_positive_patch_exists d s
  refine ⟨P, outer_positive_tube_contains d P s t ?_⟩
  simpa [hP] using P.centre_mem

/-- The constructed inner positive tubes cover the entire actual seam. -/
private theorem inner_positive_tubes_cover {K : Representative} (d : ImmersedDisk K)
    (s : UnitS3) (t : Completion.SeamTime d) :
    ∃ P : InnerPositivePatch d, Completion.innerSeam d (s, t) ∈ innerPositiveTube d P := by
  obtain ⟨P, hP⟩ := inner_positive_patch_exists d s
  refine ⟨P, inner_positive_tube_contains d P s t ?_⟩
  simpa [hP] using P.centre_mem

/-- The constructed outer seam tube has the original core positive ray
at every strictly negative time, even across changes of original chart. -/
private theorem outer_patch_negative_core_ray {K : Representative} (d : ImmersedDisk K)
    (P : OuterPositivePatch d) (r : UnitS3) (hr : r ∈ P.angular)
    (t : Completion.SeamTime d) (ht : (t : ℝ) < 0)
    (a : GlobalBlowupPieces d)
    (ha : (outerNegativeCore d ⟨(r, t), ht⟩ : GlobalBlowup d) ∈ (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (outerNegativeCore d ⟨(r, t), ht⟩ : GlobalBlowup d)
    ∃ k : ℝ, 0 < k ∧
      completionChartForm d P.sign (CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d))
        (Completion.outerSeam d (r, t)) = k • pushedCoreChartForm d a p := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let c := negativeSamplePoint d P.centre
  let z : NegativeSeam d := ⟨(r, t), ht⟩
  let e := extChartAt Completion.ambientEndModel c
  let x : Model 3 × ℝ := (chartAt (Model 3) P.centre r, (t : ℝ))
  have hrchart := P.angular_in_chart hr
  have hσ : P.sign ≠ 0 := by rcases P.sign_unit with h | h <;> rw [h] <;> norm_num
  obtain ⟨horig, hsamplepos, k0, hk0, hsampleRay⟩ := P.sample_ray r hr
  have ht0 : (seamSampleTime d : ℝ) ∈ Set.Ioo (-globalCollarWidth d) 0 :=
    ⟨(seamSampleTime d).property, seamSampleTime_negative d⟩
  have hz0source := negative_fixed_vertical_source d P.centre r hrchart (seamSampleTime d : ℝ) ht0
  have hz0coord := negative_fixed_vertical_apply d P.centre r (seamSampleTime d : ℝ) ht0
  have hleft0 := (extChartAt Completion.ambientEndModel c).left_inv hz0source
  rw [hz0coord] at hleft0
  have htarget0 := negative_fixed_vertical_target d P.centre r hrchart (seamSampleTime d : ℝ) ht0
  have horig0 : (outerNegativeCore d (e.symm (chartAt (Model 3) P.centre r, (seamSampleTime d : ℝ))) : GlobalBlowup d) ∈
      (globalPieceChart d P.original).source := by
    rw [hleft0]
    simpa [negativeVerticalPoint, negativeSamplePoint, outerNegativeCore, outerSampleCore] using horig
  have hdomain0 : (chartAt (Model 3) P.centre r, (seamSampleTime d : ℝ)) ∈
      outerNegativeFixedDomain d P.original c := ⟨htarget0, horig0⟩
  have hpositive0 : 0 < P.sign * outerNegativeFixedWeightedCoefficient d P.original c
      (chartAt (Model 3) P.centre r, (seamSampleTime d : ℝ)) := by
    rw [← hz0coord]
    simpa [c, negativeVerticalPoint, negativeSamplePoint] using hsamplepos
  have hregion0 : (chartAt (Model 3) P.centre r, (seamSampleTime d : ℝ)) ∈ outerNegativeSignRegion d c P.sign :=
    Set.mem_iUnion.mpr ⟨P.original, hdomain0, hpositive0⟩
  have htrange : (t : ℝ) ∈ Set.Ioo (-globalCollarWidth d) 0 := ⟨t.property, ht⟩
  have hregion := outer_negative_sign_extends_all_negative_time d P.centre r hrchart P.sign hσ hregion0 (t : ℝ) htrange
  obtain ⟨b, hb, hpos⟩ := Set.mem_iUnion.mp hregion
  have hzsource := negative_fixed_vertical_source d P.centre r hrchart (t : ℝ) htrange
  have hzcoord := negative_fixed_vertical_apply d P.centre r (t : ℝ) htrange
  have hleft := (extChartAt Completion.ambientEndModel c).left_inv hzsource
  rw [hzcoord] at hleft
  have hzEq : negativeVerticalPoint d r (t : ℝ) htrange = z := by
    apply Subtype.ext
    apply Prod.ext rfl
    exact Subtype.ext rfl
  rw [hzEq] at hleft
  have hRay := outer_negative_signed_chart_positive_ray d b c x P.sign P.sign_unit hb hpos
  rw [hleft] at hRay
  have hbp : (outerNegativeCore d z : GlobalBlowup d) ∈ (globalPieceChart d b).source := by
    have hh : (outerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d) ∈
        (globalPieceChart d b).source := hb.2
    rw [hleft] at hh
    exact hh
  obtain ⟨k, hk, hkform⟩ := hRay
  obtain ⟨l, hl, hlform⟩ := pushedCoreChartForms_same_ray d (outerNegativeCore d z : GlobalBlowup d) b a hbp ha
  refine ⟨k * l, mul_pos hk hl, ?_⟩
  have hseam : Completion.ambientCore d (outerNegativeCore d z : GlobalBlowup d) = Completion.outerSeam d (r, t) := by
    simpa [z, CompletionAmbientSmoothAtlas.ambientInteriorMap] using outer_negative_identification d z
  dsimp only [c, negativeSamplePoint] at hkform
  rw [← hseam, hkform, hlform, smul_smul]

/-- The constructed inner seam tube has the original core positive ray
at every strictly negative time, even across changes of original chart. -/
private theorem inner_patch_negative_core_ray {K : Representative} (d : ImmersedDisk K)
    (P : InnerPositivePatch d) (r : UnitS3) (hr : r ∈ P.angular)
    (t : Completion.SeamTime d) (ht : (t : ℝ) < 0)
    (a : GlobalBlowupPieces d)
    (ha : (innerNegativeCore d ⟨(r, t), ht⟩ : GlobalBlowup d) ∈ (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (innerNegativeCore d ⟨(r, t), ht⟩ : GlobalBlowup d)
    ∃ k : ℝ, 0 < k ∧
      completionChartForm d P.sign (CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d))
        (Completion.innerSeam d (r, t)) = k • pushedCoreChartForm d a p := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let c := negativeSamplePoint d P.centre
  let z : NegativeSeam d := ⟨(r, t), ht⟩
  let e := extChartAt Completion.ambientEndModel c
  let x : Model 3 × ℝ := (chartAt (Model 3) P.centre r, (t : ℝ))
  have hrchart := P.angular_in_chart hr
  have hσ : P.sign ≠ 0 := by rcases P.sign_unit with h | h <;> rw [h] <;> norm_num
  obtain ⟨horig, hsamplepos, k0, hk0, hsampleRay⟩ := P.sample_ray r hr
  have ht0 : (seamSampleTime d : ℝ) ∈ Set.Ioo (-globalCollarWidth d) 0 :=
    ⟨(seamSampleTime d).property, seamSampleTime_negative d⟩
  have hz0source := negative_fixed_vertical_source d P.centre r hrchart (seamSampleTime d : ℝ) ht0
  have hz0coord := negative_fixed_vertical_apply d P.centre r (seamSampleTime d : ℝ) ht0
  have hleft0 := (extChartAt Completion.ambientEndModel c).left_inv hz0source
  rw [hz0coord] at hleft0
  have htarget0 := negative_fixed_vertical_target d P.centre r hrchart (seamSampleTime d : ℝ) ht0
  have horig0 : (innerNegativeCore d (e.symm (chartAt (Model 3) P.centre r, (seamSampleTime d : ℝ))) : GlobalBlowup d) ∈
      (globalPieceChart d P.original).source := by
    rw [hleft0]
    simpa [negativeVerticalPoint, negativeSamplePoint, innerNegativeCore, innerSampleCore] using horig
  have hdomain0 : (chartAt (Model 3) P.centre r, (seamSampleTime d : ℝ)) ∈
      innerNegativeFixedDomain d P.original c := ⟨htarget0, horig0⟩
  have hpositive0 : 0 < P.sign * innerNegativeFixedWeightedCoefficient d P.original c
      (chartAt (Model 3) P.centre r, (seamSampleTime d : ℝ)) := by
    rw [← hz0coord]
    simpa [c, negativeVerticalPoint, negativeSamplePoint] using hsamplepos
  have hregion0 : (chartAt (Model 3) P.centre r, (seamSampleTime d : ℝ)) ∈ innerNegativeSignRegion d c P.sign :=
    Set.mem_iUnion.mpr ⟨P.original, hdomain0, hpositive0⟩
  have htrange : (t : ℝ) ∈ Set.Ioo (-globalCollarWidth d) 0 := ⟨t.property, ht⟩
  have hregion := inner_negative_sign_extends_all_negative_time d P.centre r hrchart P.sign hσ hregion0 (t : ℝ) htrange
  obtain ⟨b, hb, hpos⟩ := Set.mem_iUnion.mp hregion
  have hzsource := negative_fixed_vertical_source d P.centre r hrchart (t : ℝ) htrange
  have hzcoord := negative_fixed_vertical_apply d P.centre r (t : ℝ) htrange
  have hleft := (extChartAt Completion.ambientEndModel c).left_inv hzsource
  rw [hzcoord] at hleft
  have hzEq : negativeVerticalPoint d r (t : ℝ) htrange = z := by
    apply Subtype.ext
    apply Prod.ext rfl
    exact Subtype.ext rfl
  rw [hzEq] at hleft
  have hRay := inner_negative_signed_chart_positive_ray d b c x P.sign P.sign_unit hb hpos
  rw [hleft] at hRay
  have hbp : (innerNegativeCore d z : GlobalBlowup d) ∈ (globalPieceChart d b).source := by
    have hh : (innerNegativeCore d ((extChartAt Completion.ambientEndModel c).symm x) : GlobalBlowup d) ∈
        (globalPieceChart d b).source := hb.2
    rw [hleft] at hh
    exact hh
  obtain ⟨k, hk, hkform⟩ := hRay
  obtain ⟨l, hl, hlform⟩ := pushedCoreChartForms_same_ray d (innerNegativeCore d z : GlobalBlowup d) b a hbp ha
  refine ⟨k * l, mul_pos hk hl, ?_⟩
  have hseam : Completion.ambientCore d (innerNegativeCore d z : GlobalBlowup d) = Completion.innerSeam d (r, t) := by
    simpa [z, CompletionAmbientSmoothAtlas.ambientInteriorMap] using inner_negative_identification d z
  dsimp only [c, negativeSamplePoint] at hkform
  rw [← hseam, hkform, hlform, smul_smul]

/-- A nonvanishing one-sided continuous scalar that is eventually positive
on the actual negative side remains positive at the seam. -/
private theorem positive_at_zero_of_negative_side (f : ℝ → ℝ)
    (hf : ContinuousWithinAt f (Set.Iic 0) 0) (hn : f 0 ≠ 0)
    (hpos : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < f t) : 0 < f 0 := by
  have hlim : Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 (f 0)) :=
    hf.mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
  have hle : 0 ≤ f 0 := ge_of_tendsto hlim (hpos.mono fun _ h => le_of_lt h)
  exact lt_of_le_of_ne hle hn.symm

/-- Smoothness of the four-dimensional ordered determinant of a smooth
chart transition, proved from the actual finite permutation formula. -/
private theorem model4_transition_determinant_smooth (f : Model 4 → Model 4)
    (U : Set (Model 4)) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i))) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have he (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x =>
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : Model 4 →L[ℝ] ℝ)
        (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ j))) U :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : Model 4 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hd.clm_apply contDiffOn_const)
  have hsum : ContDiffOn ℝ ∞ (fun x => ∑ perm ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
      (((Equiv.Perm.sign perm : ℤ) : ℝ)) *
        ∏ i ∈ (Finset.univ : Finset (Fin 4)), (PiLp.proj 2 (fun _ : Fin 4 => ℝ) (perm i) : Model 4 →L[ℝ] ℝ)
          (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i))) U := by
    apply ContDiffOn.sum
    intro perm hperm
    refine contDiffOn_const.mul ?_
    apply contDiffOn_prod
    intro i hi
    exact he (perm i) i
  simpa only [Basis.det_apply, Matrix.det_apply', Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, PiLp.proj_apply] using hsum

/-- Actual completion chart overlap in an arbitrary selected extChart. -/
private def completionChartOverlap {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    Completion.Ambient d → Set (Model 4) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  exact fun a => (extChartAt (𝓡 4) a).target ∩ (extChartAt (𝓡 4) a).symm ⁻¹' e.source

private theorem completionChartOverlap_open {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ∀ a, IsOpen (completionChartOverlap d e a) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  dsimp only
  intro a
  change IsOpen ((extChartAt (𝓡 4) a).target ∩ (extChartAt (𝓡 4) a).symm ⁻¹' e.source)
  exact (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) e.open_source

private theorem completionChart_transition_smooth {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    ∀ a, ContDiffOn ℝ ∞ (e ∘ (extChartAt (𝓡 4) a).symm) (completionChartOverlap d e a) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro he a
  have ha : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ e e.source := by
    simpa using (contMDiffOn_of_mem_maximalAtlas he)
  have hb : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a).symm
      (completionChartOverlap d e a) := by
    apply (contMDiffOn_extChartAt_symm a).mono
    exact inter_subset_left
  apply ContMDiffOn.contDiffOn
  exact ha.comp hb (fun x hx => hx.2)

/-- Fixed actual chart form evaluated on the selected chartFrame equals the
signed Jacobian determinant of the actual chart transition. -/
private theorem completionChartForm_frame_eq_jacobian {K : Representative}
    (d : ImmersedDisk K) (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) (c : ℝ) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    ∀ (a : Completion.Ambient d) (x : Model 4), x ∈ completionChartOverlap d e a →
      completionChartForm d c e ((extChartAt (𝓡 4) a).symm x) (chartFrame a x) =
        coefficientSign c * (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
          (fun i => fderiv ℝ (e ∘ (extChartAt (𝓡 4) a).symm) x
            (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro he a x hx
  have hp : (extChartAt (𝓡 4) a).symm x ∈ e.source := hx.2
  have h_e : MDifferentiableAt (𝓡 4) (𝓡 4) e ((extChartAt (𝓡 4) a).symm x) :=
    (contMDiffAt_of_mem_maximalAtlas he hp).mdifferentiableAt (by simp)
  have h_inv : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm x :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a x hx.1).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hx.1)).mdifferentiableAt (by simp)
  have hv : (fun i => mvfderiv (𝓡 4) (e.extend (𝓡 4))
      ((extChartAt (𝓡 4) a).symm x) (chartFrame a x i)) =
      (fun i => fderiv ℝ (e ∘ (extChartAt (𝓡 4) a).symm) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
    funext i
    let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (EuclideanSpace.basisFun (Fin 4) ℝ i)
    have hc := mvfderiv_comp_apply x h_e h_inv u
    rw [mvfderiv_eq_fderiv] at hc
    simp only [ContinuousLinearMap.comp_apply] at hc
    have hu : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap u =
        EuclideanSpace.basisFun (Fin 4) ℝ i := by
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply _
    rw [hu] at hc
    simpa only [chartFrame, u, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      Function.id_comp, id_eq] using hc.symm
  rw [completionChartForm_apply, hv]

/-- The actual local form satisfies B104's chartFrame smoothness on every
open refinement of its maximal chart source. -/
private theorem completionChartForm_coefficients_smooth {K : Representative}
    (d : ImmersedDisk K) (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) (c : ℝ) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    ∀ a : Completion.Ambient d,
      ContDiffOn ℝ ∞ (fun x : Model 4 => completionChartForm d c e
        ((extChartAt (𝓡 4) a).symm x) (chartFrame a x)) (completionChartOverlap d e a) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro he a
  have hdet := model4_transition_determinant_smooth (e ∘ (extChartAt (𝓡 4) a).symm)
    (completionChartOverlap d e a) (completionChartOverlap_open d e a)
    (completionChart_transition_smooth d e he a)
  apply (contDiffOn_const.mul hdet).congr
  intro x hx
  exact completionChartForm_frame_eq_jacobian d e c he a x hx

/-- Every signed actual maximal chart form is nonzero on its source. -/
private theorem completionChartForm_nonzero {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) (c : ℝ)
    (q : Completion.Ambient d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) → q ∈ e.source →
    completionChartForm d c e q ≠ 0 := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro he hq
  obtain ⟨v, hv⟩ := completionChartForm_positive_frame d q e c he hq
  intro hz
  rw [hz] at hv
  simpa using hv

/-- B104 chartFrame smoothness on an arbitrary open signed refinement of the
actual maximal chart source. -/
private theorem completionChartForm_refinement_smooth {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) (c : ℝ)
    (U : Set (Completion.Ambient d)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) → U ⊆ e.source →
    ∀ a : Completion.Ambient d,
      ContDiffOn ℝ ∞ (fun x : Model 4 => completionChartForm d c e
        ((extChartAt (𝓡 4) a).symm x) (chartFrame a x))
        ((extChartAt (𝓡 4) a).target ∩ (extChartAt (𝓡 4) a).symm ⁻¹' U) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro he hU a
  apply (completionChartForm_coefficients_smooth d e c he a).mono
  intro x hx
  exact ⟨hx.1, hU hx.2⟩

/-- The actual outer fullwidth positive tube refines the exact B79 chart
whose signed form it carries. -/
private theorem outer_positive_tube_subset_chart {K : Representative} (d : ImmersedDisk K)
    (P : OuterPositivePatch d) :
    outerPositiveTube d P ⊆ (CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d)).source := by
  rintro q ⟨⟨s, t⟩, ⟨hs, _⟩, rfl⟩
  exact outer_sample_chart_covers_full_time d P.centre s t (P.angular_in_chart hs)

/-- The actual inner fullwidth positive tube refines the exact B79 chart
whose signed form it carries. -/
private theorem inner_positive_tube_subset_chart {K : Representative} (d : ImmersedDisk K)
    (P : InnerPositivePatch d) :
    innerPositiveTube d P ⊆ (CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d)).source := by
  rintro q ⟨⟨s, t⟩, ⟨hs, _⟩, rfl⟩
  exact inner_sample_chart_covers_full_time d P.centre s t (P.angular_in_chart hs)

/-- Determinant of a 4D continuous linear map is continuous in the
operator topology, via the actual ordered basis and matrix determinant. -/
private theorem model4_operator_determinant_continuous :
    Continuous (fun L : Model 4 →L[ℝ] Model 4 =>
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => L (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hc : Continuous (fun L : Model 4 →L[ℝ] Model 4 => b.toMatrix (fun i => L (b i))) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have h : Continuous (fun L : Model 4 →L[ℝ] Model 4 =>
        (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : Model 4 →L[ℝ] ℝ) (L (b j))) :=
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : Model 4 →L[ℝ] ℝ).continuous.comp
        (continuous_id.clm_apply continuous_const)
    simpa only [b, Basis.toMatrix_apply, Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, PiLp.proj_apply] using h
  have hdet : Continuous (Matrix.det : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :=
    Continuous.matrix_det continuous_id
  simpa only [b, Basis.det_apply, Function.comp_def, OrthonormalBasis.coe_toBasis] using hdet.comp hc

/-- In the literal original half-space range, a smooth within-map has
continuous within-Jacobian determinant, including at its boundary. -/
private theorem halfspace_within_jacobian_continuous (f : Model 4 → Model 4) (x : Model 4)
    (hx : x ∈ range (𝓡∂ 4)) (hf : ContDiffWithinAt ℝ ∞ f (range (𝓡∂ 4)) x) :
    ContinuousWithinAt (fun y => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => fderivWithin ℝ f (range (𝓡∂ 4)) y (EuclideanSpace.basisFun (Fin 4) ℝ i)))
      (range (𝓡∂ 4)) x := by
  have hD := hf.continuousWithinAt_fderivWithin (𝓡∂ 4).uniqueDiffOn (by simp) hx
  exact model4_operator_determinant_continuous.continuousAt.comp_continuousWithinAt hD

/-- The actual core-to-completion-chart transition is smooth within the
original half-space at every source point, including the original boundary. -/
private theorem actual_core_chart_transition_contDiffWithinAt {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d) (a : GlobalBlowupPieces d)
    (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    p ∈ (globalPieceChart d a).source →
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ e.source →
    ContDiffWithinAt ℝ ∞ (e ∘ Completion.ambientCore d ∘
      ((globalPieceChart d a).extend (𝓡∂ 4)).symm) (range (𝓡∂ 4))
        (((globalPieceChart d a).extend (𝓡∂ 4)) p) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro ha he hp
  have hma : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hmap : ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ (e ∘ Completion.ambientCore d) p :=
    (contMDiffAt_of_mem_maximalAtlas he hp).comp p A.core_smooth.contMDiffAt
  have ht : e (Completion.ambientCore d p) ∈ (chartAt (Model 4) (e (Completion.ambientCore d p))).source :=
    mem_chart_source _ _
  have hcoord := (contMDiffAt_iff_of_mem_maximalAtlas hma
    (chart_mem_maximalAtlas (I := 𝓡 4) (e (Completion.ambientCore d p))) ha ht).mp hmap
  simpa [chartAt_self_eq, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
    Function.comp_def] using hcoord.2

/-- The actual half-space core-to-completion chart Jacobian is invertible
at every original point, including the boundary, by B97 and both actual
chart derivatives. -/
private theorem actual_core_chart_transition_jacobian_injective {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d) (a : GlobalBlowupPieces d)
    (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    p ∈ (globalPieceChart d a).source →
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ e.source →
    Function.Injective (fderivWithin ℝ (e ∘ Completion.ambientCore d ∘
      ((globalPieceChart d a).extend (𝓡∂ 4)).symm) (range (𝓡∂ 4))
        (((globalPieceChart d a).extend (𝓡∂ 4)) p)) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro ha he hp
  let E := (globalPieceChart d a).extend (𝓡∂ 4)
  let x := E p
  have hma : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hme : e ∈ IsManifold.maximalAtlas (𝓡 4) 1 (Completion.Ambient d) :=
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓡 4) (by simp)) he
  have hsource : p ∈ E.source := by simpa [E, OpenPartialHomeomorph.extend_source] using ha
  have htarget : x ∈ E.target := E.map_source hsource
  have hleft : E.symm x = p := E.left_inv hsource
  have hInv := (isInvertible_mfderivWithin_extend_symm hma htarget).injective
  have hcore : Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p) :=
    actual_core_derivative_injective d p
  have heInv := (isInvertible_mfderiv_extend hme hp).injective
  have heCoord : Function.Injective (mvfderiv (𝓡 4) e (Completion.ambientCore d p)) := by
    intro u v huv
    apply heInv
    simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp]
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (Completion.ambientCore d p))).injective
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (Completion.ambientCore d p))).toContinuousLinearMap
        ((mfderiv (𝓡 4) 𝓘(ℝ, Model 4) e (Completion.ambientCore d p)) u) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (Completion.ambientCore d p))).toContinuousLinearMap
        ((mfderiv (𝓡 4) 𝓘(ℝ, Model 4) e (Completion.ambientCore d p)) v)
    simpa only [mvfderiv, ContinuousLinearMap.comp_apply] using huv
  have hcoreMD : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p :=
    A.core_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have heMD := (contMDiffAt_of_mem_maximalAtlas he hp).mdifferentiableAt (by simp)
  have hgMD : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, Model 4) (e ∘ Completion.ambientCore d) p :=
    heMD.comp p hcoreMD
  have hgInj : Function.Injective (mvfderiv (𝓡∂ 4) (e ∘ Completion.ambientCore d) p) := by
    rw [mvfderiv_comp p heMD hcoreMD]
    exact heCoord.comp hcore
  have hfMD := mdifferentiableWithinAt_extend_symm hma htarget
  have hu := (𝓡∂ 4).uniqueMDiffOn x ((globalPieceChart d a).extend_target_subset_range htarget)
  have hgAt : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, Model 4)
      (e ∘ Completion.ambientCore d) (E.symm x) := by
    rw [hleft]
    exact hgMD
  have hchain := mvfderiv_comp_mfderivWithin x hgAt hfMD hu
  rw [mvfderivWithin_eq_fderivWithin, Function.comp_assoc] at hchain
  have hcomp : Function.Injective ((fderivWithin ℝ (e ∘ Completion.ambientCore d ∘ E.symm)
      (range (𝓡∂ 4)) x).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap) := by
    rw [hchain, hleft]
    change Function.Injective (fun w =>
      mvfderiv (𝓡∂ 4) (e ∘ Completion.ambientCore d) p
        (mfderivWithin 𝓘(ℝ, Model 4) (𝓡∂ 4) E.symm (range (𝓡∂ 4)) x w))
    exact hgInj.comp hInv
  intro u v huv
  change (fderivWithin ℝ (e ∘ Completion.ambientCore d ∘ E.symm) (range (𝓡∂ 4)) x) u =
    (fderivWithin ℝ (e ∘ Completion.ambientCore d ∘ E.symm) (range (𝓡∂ 4)) x) v at huv
  have hU : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) = u :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply u
  have hV : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) = v :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply v
  have hEq : ((fderivWithin ℝ (e ∘ Completion.ambientCore d ∘ E.symm) (range (𝓡∂ 4)) x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) =
    ((fderivWithin ℝ (e ∘ Completion.ambientCore d ∘ E.symm) (range (𝓡∂ 4)) x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) := by
    simp only [ContinuousLinearMap.comp_apply, hU, hV]
    exact huv
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective (hcomp hEq)

/-- The original coefficient multiplied by the genuine core-to-chart
within Jacobian. It keeps the original half-space and coefficient unchanged. -/
private def coreChartWeightedJacobian {K : Representative} (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4))
    (x : Model 4) : ℝ :=
  globalOrientationCoefficient d a x *
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => fderivWithin ℝ (e ∘ Completion.ambientCore d ∘
        ((globalPieceChart d a).extend (𝓡∂ 4)).symm) (range (𝓡∂ 4)) x
          (EuclideanSpace.basisFun (Fin 4) ℝ i))

/-- The actual weighted transition Jacobian has a continuous one-sided
extension at every original core point, including the boundary. -/
private theorem coreChartWeightedJacobian_continuousWithinAt {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d) (a : GlobalBlowupPieces d)
    (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    p ∈ (globalPieceChart d a).source →
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ e.source →
    ContinuousWithinAt (coreChartWeightedJacobian d a e) (range (𝓡∂ 4))
      (((globalPieceChart d a).extend (𝓡∂ 4)) p) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro ha he hp
  let x := ((globalPieceChart d a).extend (𝓡∂ 4)) p
  have htarget : x ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target :=
    ((globalPieceChart d a).extend (𝓡∂ 4)).map_source (by
      simpa [OpenPartialHomeomorph.extend_source] using ha)
  have hx : x ∈ range (𝓡∂ 4) := (globalPieceChart d a).extend_target_subset_range htarget
  have hcoeff : ContinuousWithinAt (globalOrientationCoefficient d a) (range (𝓡∂ 4)) x :=
    ((original_atlas_applied d).2.1 a x htarget).mono_of_mem_nhdsWithin
      ((globalPieceChart d a).extend_target_mem_nhdsWithin ha)
  have hdiff := actual_core_chart_transition_contDiffWithinAt d p a e ha he hp
  have hjac := halfspace_within_jacobian_continuous _ x hx hdiff
  exact hcoeff.mul hjac

/-- The same actual weighted Jacobian is nonzero at every original point,
boundary included. -/
private theorem coreChartWeightedJacobian_ne_zero {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d) (a : GlobalBlowupPieces d)
    (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    p ∈ (globalPieceChart d a).source →
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ e.source →
    coreChartWeightedJacobian d a e (((globalPieceChart d a).extend (𝓡∂ 4)) p) ≠ 0 := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro ha he hp
  let x := ((globalPieceChart d a).extend (𝓡∂ 4)) p
  let J := fderivWithin ℝ (e ∘ Completion.ambientCore d ∘
    ((globalPieceChart d a).extend (𝓡∂ 4)).symm) (range (𝓡∂ 4)) x
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have htarget : x ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target :=
    ((globalPieceChart d a).extend (𝓡∂ 4)).map_source (by
      simpa [OpenPartialHomeomorph.extend_source] using ha)
  have hc := (original_atlas_applied d).2.2.1 a x htarget
  have hJ := actual_core_chart_transition_jacobian_injective d p a e ha he hp
  have hdet : b.det (J ∘ b) ≠ 0 := by
    change b.det (J.toLinearMap ∘ b) ≠ 0
    rw [b.det_comp, b.det_self, mul_one]
    intro hz
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at hz
    exact hz (LinearMap.ker_eq_bot.mpr hJ)
  exact mul_ne_zero hc hdet

/-- The actual original chart converts a manifold vector derivative into
the half-space within derivative of its coordinate expression. -/
private theorem original_chart_mvfderiv_chain {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d) (a : GlobalBlowupPieces d)
    (g : GlobalBlowup d → Model 4) (ha : p ∈ (globalPieceChart d a).source)
    (hg : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, Model 4) g p)
    (v : TangentSpace (𝓡∂ 4) p) :
    mvfderiv (𝓡∂ 4) g p v =
      fderivWithin ℝ (g ∘ ((globalPieceChart d a).extend (𝓡∂ 4)).symm)
        (range (𝓡∂ 4)) (((globalPieceChart d a).extend (𝓡∂ 4)) p)
        (mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p v) := by
  let e := globalPieceChart d a
  let x := (e.extend (𝓡∂ 4)) p
  have hm : e ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hs : p ∈ (e.extend (𝓡∂ 4)).source := by simpa [OpenPartialHomeomorph.extend_source, e] using ha
  have ht : x ∈ (e.extend (𝓡∂ 4)).target := (e.extend (𝓡∂ 4)).map_source hs
  have hleft : (e.extend (𝓡∂ 4)).symm x = p := (e.extend (𝓡∂ 4)).left_inv hs
  have hi := mdifferentiableWithinAt_extend_symm hm ht
  have hu := (𝓡∂ 4).uniqueMDiffOn x (e.extend_target_subset_range ht)
  have hgAt : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, Model 4) g ((e.extend (𝓡∂ 4)).symm x) := by
    rw [hleft]
    exact hg
  have hcomp := mvfderiv_comp_mfderivWithin x hgAt hi hu
  rw [mvfderivWithin_eq_fderivWithin] at hcomp
  let E := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  have hback : (mfderivWithin 𝓘(ℝ, Model 4) (𝓡∂ 4)
      (e.extend (𝓡∂ 4)).symm (range (𝓡∂ 4)) x)
      (E.symm (mvfderiv (𝓡∂ 4) (e.extend (𝓡∂ 4)) p v)) = v := by
    have h := congrArg (fun T => T v) (mfderivWithin_extend_symm_comp_mfderiv_extend' hm ha)
    change (mfderivWithin 𝓘(ℝ, Model 4) (𝓡∂ 4)
      (e.extend (𝓡∂ 4)).symm (range (𝓡∂ 4)) x)
      ((mfderiv (𝓡∂ 4) 𝓘(ℝ, Model 4) (e.extend (𝓡∂ 4)) p) v) = v at h
    have hv : E.symm (mvfderiv (𝓡∂ 4) (e.extend (𝓡∂ 4)) p v) =
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, Model 4) (e.extend (𝓡∂ 4)) p) v := by
      change E.symm (E ((mfderiv (𝓡∂ 4) 𝓘(ℝ, Model 4) (e.extend (𝓡∂ 4)) p) v)) = _
      exact E.symm_apply_apply _
    rw [hv]
    exact h
  have h := congrArg (fun T => T (E.symm (mvfderiv (𝓡∂ 4) (e.extend (𝓡∂ 4)) p v))) hcomp
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [hback, hleft] at h
  have hcancel := E.apply_symm_apply (mvfderiv (𝓡∂ 4) (e.extend (𝓡∂ 4)) p v)
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
    (E.symm (mvfderiv (𝓡∂ 4) (e.extend (𝓡∂ 4)) p v)) = _ at hcancel
  rw [hcancel] at h
  exact h.symm

/-- The actual within Jacobian transports the original chart coordinate of
each core tangent vector into the actual completion chart coordinate. -/
private theorem actual_core_chart_transition_on_vector {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d) (a : GlobalBlowupPieces d)
    (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    p ∈ (globalPieceChart d a).source →
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ e.source → ∀ v : TangentSpace (𝓡∂ 4) p,
      mvfderiv (𝓡 4) (e.extend (𝓡 4)) (Completion.ambientCore d p)
        (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p v) =
      fderivWithin ℝ (e ∘ Completion.ambientCore d ∘
        ((globalPieceChart d a).extend (𝓡∂ 4)).symm) (range (𝓡∂ 4))
        (((globalPieceChart d a).extend (𝓡∂ 4)) p)
        (mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p v) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro ha he hp v
  have heMD := (contMDiffAt_of_mem_maximalAtlas he hp).mdifferentiableAt (by simp)
  have hcMD : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p :=
    A.core_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h1 := mvfderiv_comp_apply p heMD hcMD v
  have h2 := original_chart_mvfderiv_chain d p a (e ∘ Completion.ambientCore d) ha
    (heMD.comp p hcMD) v
  simpa only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
    Function.id_comp, Function.comp_assoc] using h1.symm.trans h2

/-- Positive sign of the actual weighted core-to-chart within Jacobian
forces the signed completion form to be positive on every original positive
frame, with all original boundary points retained. -/
private theorem weighted_core_chart_sign_implies_original_frame_positive {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d) (a : GlobalBlowupPieces d)
    (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) (c : ℝ) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    p ∈ (globalPieceChart d a).source →
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ e.source →
    0 < coefficientSign c * coreChartWeightedJacobian d a e
      (((globalPieceChart d a).extend (𝓡∂ 4)) p) →
    ∀ v : Fin 4 → TangentSpace (𝓡∂ 4) p, Completion.PositiveAmbientFrame d p v →
      0 < completionChartForm d c e (Completion.ambientCore d p)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro ha he hp hw v hv
  let x := ((globalPieceChart d a).extend (𝓡∂ 4)) p
  let J := fderivWithin ℝ (e ∘ Completion.ambientCore d ∘
    ((globalPieceChart d a).extend (𝓡∂ 4)).symm) (range (𝓡∂ 4)) x
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let va : Fin 4 → Model 4 := fun i => mvfderiv (𝓡∂ 4)
    ((globalPieceChart d a).extend (𝓡∂ 4)) p (v i)
  have hframe : 0 < globalOrientationCoefficient d a x * B.det va :=
    positive_frame_in_every_original_chart d p v hv a ha
  have hc : globalOrientationCoefficient d a x ≠ 0 := by
    intro hc0
    rw [hc0, zero_mul] at hframe
    exact (lt_irrefl (0 : ℝ)) hframe
  have hcoords : (fun i => mvfderiv (𝓡 4) (e.extend (𝓡 4)) (Completion.ambientCore d p)
      (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i))) = J.toLinearMap ∘ va := by
    funext i
    exact actual_core_chart_transition_on_vector d p a e ha he hp (v i)
  have hdet : B.det (J.toLinearMap ∘ B) = LinearMap.det J.toLinearMap := by
    rw [B.det_comp, B.det_self, mul_one]
  have hweighted : 0 < globalOrientationCoefficient d a x * coefficientSign c * LinearMap.det J.toLinearMap := by
    change 0 < coefficientSign c * (globalOrientationCoefficient d a x * B.det (J.toLinearMap ∘ B)) at hw
    rw [hdet] at hw
    convert hw using 1 <;> ring
  rw [completionChartForm_apply, hcoords, B.det_comp]
  exact weighted_overlap_preserves_positive _ _ _ _ hc hframe hweighted

/-- Conversely, positivity of the actual signed completion form on one
original positive frame makes the actual weighted Jacobian positive. -/
private theorem original_frame_positive_implies_weighted_core_chart_sign {K : Representative}
    (d : ImmersedDisk K) (p : GlobalBlowup d) (a : GlobalBlowupPieces d)
    (e : OpenPartialHomeomorph (Completion.Ambient d) (Model 4)) (c : ℝ) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    p ∈ (globalPieceChart d a).source →
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ e.source →
    ∀ v : Fin 4 → TangentSpace (𝓡∂ 4) p, Completion.PositiveAmbientFrame d p v →
      0 < completionChartForm d c e (Completion.ambientCore d p)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) →
      0 < coefficientSign c * coreChartWeightedJacobian d a e
        (((globalPieceChart d a).extend (𝓡∂ 4)) p) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro ha he hp v hv hα
  let x := ((globalPieceChart d a).extend (𝓡∂ 4)) p
  let J := fderivWithin ℝ (e ∘ Completion.ambientCore d ∘
    ((globalPieceChart d a).extend (𝓡∂ 4)).symm) (range (𝓡∂ 4)) x
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let va : Fin 4 → Model 4 := fun i => mvfderiv (𝓡∂ 4)
    ((globalPieceChart d a).extend (𝓡∂ 4)) p (v i)
  have hframe : 0 < globalOrientationCoefficient d a x * B.det va :=
    positive_frame_in_every_original_chart d p v hv a ha
  have hnonzero : B.det va ≠ 0 := by
    intro h
    rw [h, mul_zero] at hframe
    exact (lt_irrefl (0 : ℝ)) hframe
  have hcoords : (fun i => mvfderiv (𝓡 4) (e.extend (𝓡 4)) (Completion.ambientCore d p)
      (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i))) = J.toLinearMap ∘ va := by
    funext i
    exact actual_core_chart_transition_on_vector d p a e ha he hp (v i)
  have hα' : 0 < coefficientSign c * (LinearMap.det J.toLinearMap * B.det va) := by
    rw [completionChartForm_apply] at hα
    change 0 < coefficientSign c * B.det
      (fun i => mvfderiv (𝓡 4) (e.extend (𝓡 4)) (Completion.ambientCore d p)
        (mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i))) at hα
    rw [hcoords, B.det_comp] at hα
    exact hα
  have hprod : 0 < (B.det va * B.det va) *
      (coefficientSign c * (globalOrientationCoefficient d a x * LinearMap.det J.toLinearMap)) := by
    have h := mul_pos hα' hframe
    convert h using 1 <;> ring
  have hw := (mul_pos_iff_of_pos_left (mul_self_pos.mpr hnonzero)).mp hprod
  have hdet : B.det (J.toLinearMap ∘ B) = LinearMap.det J.toLinearMap := by
    rw [B.det_comp, B.det_self, mul_one]
  change 0 < coefficientSign c * (globalOrientationCoefficient d a x * B.det (J.toLinearMap ∘ B))
  rw [hdet]
  exact hw

private def collarBoundaryApproach {K : Representative} (d : ImmersedDisk K)
    (n : ℕ) : CollarTime (globalCollarWidth d) :=
  ⟨globalCollarWidth d / ((n : ℝ) + 2), by
    have hw := (globalCollarWidth_properties d).1
    constructor
    · positivity
    · apply div_lt_self hw
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith⟩

private theorem collarBoundaryApproach_pos {K : Representative} (d : ImmersedDisk K)
    (n : ℕ) : 0 < (collarBoundaryApproach d n : ℝ) := by
  change 0 < globalCollarWidth d / ((n : ℝ) + 2)
  have hw := (globalCollarWidth_properties d).1
  positivity

private theorem collarBoundaryApproach_tendsto {K : Representative} (d : ImmersedDisk K) :
    Tendsto (collarBoundaryApproach d) atTop (𝓝 (globalCollarTimeZero d)) := by
  apply tendsto_subtype_rng.mpr
  have h := (tendsto_const_div_atTop_nhds_zero_nat (globalCollarWidth d)).comp
    (tendsto_add_atTop_nat 2)
  simpa [collarBoundaryApproach, globalCollarTimeZero, Nat.cast_add, Function.comp_def] using h

private theorem outerCollarBoundaryApproach_tendsto {K : Representative}
    (d : ImmersedDisk K) (s : UnitS3) :
    Tendsto (fun n : ℕ => globalOuterCollar d (s, collarBoundaryApproach d n)) atTop
      (𝓝 (globalOuterCollar d (s, globalCollarTimeZero d))) := by
  exact (globalOuterCollar_smooth d).continuous.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (collarBoundaryApproach_tendsto d))

private theorem innerCollarBoundaryApproach_tendsto {K : Representative}
    (d : ImmersedDisk K) (s : UnitS3) :
    Tendsto (fun n : ℕ => globalInnerCollar d (s, collarBoundaryApproach d n)) atTop
      (𝓝 (globalInnerCollar d (s, globalCollarTimeZero d))) := by
  exact (globalInnerCollar_smooth d).continuous.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (collarBoundaryApproach_tendsto d))

private theorem collarBoundaryApproach_negative_time {K : Representative}
    (d : ImmersedDisk K) (n : ℕ) :
    (collarNegativeTime d (collarBoundaryApproach d n) : ℝ) < 0 := by
  change -(collarBoundaryApproach d n : ℝ) < 0
  exact neg_neg_of_pos (collarBoundaryApproach_pos d n)

private theorem outer_negative_sequence_weighted_positive {K : Representative}
    (d : ImmersedDisk K) (P : OuterPositivePatch d) (r : UnitS3) (hr : r ∈ P.angular)
    (n : ℕ) (a : GlobalBlowupPieces d)
    (ha : (outerNegativeCore d ⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
      collarBoundaryApproach_negative_time d n⟩ : GlobalBlowup d) ∈
        (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (outerNegativeCore d ⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
      collarBoundaryApproach_negative_time d n⟩ : GlobalBlowup d)
    let e := CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d)
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ e.source →
    0 < coefficientSign P.sign * coreChartWeightedJacobian d a e
      (((globalPieceChart d a).extend (𝓡∂ 4)) p) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro he hp
  let t := collarNegativeTime d (collarBoundaryApproach d n)
  let ht := collarBoundaryApproach_negative_time d n
  let p : GlobalBlowup d := outerNegativeCore d ⟨(r, t), ht⟩
  let e := CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d)
  obtain ⟨v, hv⟩ := original_positive_frame_exists d p
  have hβ := pushedCoreChartForm_positive_every_original_frame d p v hv a ha
  obtain ⟨k, hk, hRay⟩ := outer_patch_negative_core_ray d P r hr t ht a ha
  have hid : Completion.ambientCore d p = Completion.outerSeam d (r, t) := by
    simpa [p, CompletionAmbientSmoothAtlas.ambientInteriorMap] using
      outer_negative_identification d (⟨(r, t), ht⟩ : NegativeSeam d)
  have hα : 0 < completionChartForm d P.sign e (Completion.ambientCore d p)
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) := by
    rw [← hid] at hRay
    rw [hRay]
    simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using mul_pos hk hβ
  exact original_frame_positive_implies_weighted_core_chart_sign d p a e P.sign
    ha he hp v hv hα

-- This lemma is the continuity/nonzero endgame. The hseq_* arguments are
-- geometric sequence facts, not orientation assumptions. They remain to be
-- supplied from outerCollarBoundaryApproach_tendsto and openness/continuity
-- of the original and completion charts; see notes below.
private theorem outer_boundary_frame_positive_of_chart_sequence {K : Representative}
    (d : ImmersedDisk K) (P : OuterPositivePatch d) (r : UnitS3) (hr : r ∈ P.angular)
    (a : GlobalBlowupPieces d)
    (ha : globalOuterCollar d (r, globalCollarTimeZero d) ∈ (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := globalOuterCollar d (r, globalCollarTimeZero d)
    let e := CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d)
    let q := fun n : ℕ => (outerNegativeCore d
      ⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
        collarBoundaryApproach_negative_time d n⟩ : GlobalBlowup d)
    let E := (globalPieceChart d a).extend (𝓡∂ 4)
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ e.source →
    (∀ᶠ n in atTop, q n ∈ (globalPieceChart d a).source ∧
      Completion.ambientCore d (q n) ∈ e.source) →
    Tendsto (fun n => E (q n)) atTop (𝓝 (E p)) →
    (∀ᶠ n in atTop, E (q n) ∈ range (𝓡∂ 4)) →
    ∀ v : Fin 4 → TangentSpace (𝓡∂ 4) p, Completion.PositiveAmbientFrame d p v →
      0 < completionChartForm d P.sign e (Completion.ambientCore d p)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro he hp hsource hcoords hrange v hv
  let p := globalOuterCollar d (r, globalCollarTimeZero d)
  let e := CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d)
  let q : ℕ → GlobalBlowup d := fun n => outerNegativeCore d
    ⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
      collarBoundaryApproach_negative_time d n⟩
  let E := (globalPieceChart d a).extend (𝓡∂ 4)
  have hwithin : Tendsto (fun n => E (q n)) atTop (𝓝[range (𝓡∂ 4)] (E p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcoords, hrange⟩
  have hcont := coreChartWeightedJacobian_continuousWithinAt d p a e ha he hp
  have hlim : Tendsto (fun n => coefficientSign P.sign * coreChartWeightedJacobian d a e (E (q n)))
      atTop (𝓝 (coefficientSign P.sign * coreChartWeightedJacobian d a e (E p))) :=
    tendsto_const_nhds.mul ((show Tendsto (coreChartWeightedJacobian d a e)
      (𝓝[range (𝓡∂ 4)] (E p)) (𝓝 (coreChartWeightedJacobian d a e (E p))) from hcont).comp hwithin)
  have hnonneg : 0 ≤ coefficientSign P.sign * coreChartWeightedJacobian d a e (E p) := by
    apply ge_of_tendsto hlim
    filter_upwards [hsource] with n hn
    exact le_of_lt (outer_negative_sequence_weighted_positive d P r hr n a hn.1 he hn.2)
  have hsign : coefficientSign P.sign ≠ 0 := by
    unfold coefficientSign
    split_ifs <;> norm_num
  have hnz : coefficientSign P.sign * coreChartWeightedJacobian d a e (E p) ≠ 0 :=
    mul_ne_zero hsign (coreChartWeightedJacobian_ne_zero d p a e ha he hp)
  have hpos : 0 < coefficientSign P.sign * coreChartWeightedJacobian d a e (E p) :=
    lt_of_le_of_ne hnonneg (Ne.symm hnz)
  exact weighted_core_chart_sign_implies_original_frame_positive d p a e P.sign
    ha he hp hpos v hv

-- Outstanding concrete supply (not proved or assumed globally):
-- 1. Show q n = globalOuterCollar d (r, collarBoundaryApproach d n) by
--    unfolding outerNegativeCore, negativeCollarMap, compactSeamTime and
--    collarNegativeTime; use subtype extensionality where necessary.
-- 2. Thus q tends to p by outerCollarBoundaryApproach_tendsto; original chart
--    open_source and ha yield eventual original-source membership. Its
--    extend continuousAt at p gives hcoords and extend_target_subset_range
--    gives hrange. Exact continuousAt lemma/API needs checking.
-- 3. Ambient chart he is supplied by the actual ambient atlas membership of
--    outerSeamChart; hp follows outer_collar_exact_seam at time zero and
--    outer_sample_chart_covers_full_time using P.angular_in_chart hr.
--    The same full-time coverage + outer_negative_identification supplies
--    the second part of hsource for every n.
-- No fresh global positive orientation or positive Jacobian input is used.


-- Supply the remaining geometric inputs to the endgame above. This is actual
-- code, still NOT ELABORATED. All helpers preserve original collar values.
private theorem outer_negative_sequence_eq_original_collar {K : Representative}
    (d : ImmersedDisk K) (r : UnitS3) (n : ℕ) :
    (outerNegativeCore d ⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
      collarBoundaryApproach_negative_time d n⟩ : GlobalBlowup d) =
      globalOuterCollar d (r, collarBoundaryApproach d n) := by
  change globalOuterCollar d (r, Completion.compactSeamTime d
    (collarNegativeTime d (collarBoundaryApproach d n))
      (le_of_lt (collarBoundaryApproach_negative_time d n))) = _
  congr 1
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [Completion.compactSeamTime, collarNegativeTime]

private theorem outer_boundary_frame_positive_actual {K : Representative}
    (d : ImmersedDisk K) (P : OuterPositivePatch d) (r : UnitS3) (hr : r ∈ P.angular)
    (a : GlobalBlowupPieces d)
    (ha : globalOuterCollar d (r, globalCollarTimeZero d) ∈ (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := globalOuterCollar d (r, globalCollarTimeZero d)
    let e := CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d)
    ∀ v : Fin 4 → TangentSpace (𝓡∂ 4) p, Completion.PositiveAmbientFrame d p v →
      0 < completionChartForm d P.sign e (Completion.ambientCore d p)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let p := globalOuterCollar d (r, globalCollarTimeZero d)
  let e := CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d)
  let E := (globalPieceChart d a).extend (𝓡∂ 4)
  let q : ℕ → GlobalBlowup d := fun n => outerNegativeCore d
    ⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
      collarBoundaryApproach_negative_time d n⟩
  have he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) :=
    A.outer_charts (P.centre, seamSampleTime d)
  have hrchart : r ∈ (chartAt (Model 3) P.centre).source := P.angular_in_chart hr
  have hp : Completion.ambientCore d p ∈ e.source := by
    have hc := outer_sample_chart_covers_full_time d P.centre r
      (collarNegativeTime d (globalCollarTimeZero d)) hrchart
    rw [outer_collar_exact_seam] at hc
    exact hc
  have hq : Tendsto q atTop (𝓝 p) := by
    have h := outerCollarBoundaryApproach_tendsto d r
    simpa only [q, p, outer_negative_sequence_eq_original_collar] using h
  have horig : ∀ᶠ n in atTop, q n ∈ (globalPieceChart d a).source :=
    hq ((globalPieceChart d a).open_source.mem_nhds ha)
  have hamb : ∀ n, Completion.ambientCore d (q n) ∈ e.source := by
    intro n
    have hc := outer_sample_chart_covers_full_time d P.centre r
      (collarNegativeTime d (collarBoundaryApproach d n)) hrchart
    have hi : Completion.ambientCore d (q n) = Completion.outerSeam d
        (r, collarNegativeTime d (collarBoundaryApproach d n)) := by
      simpa [q, CompletionAmbientSmoothAtlas.ambientInteriorMap] using
        outer_negative_identification d
          (⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
            collarBoundaryApproach_negative_time d n⟩ : NegativeSeam d)
    simpa only [hi] using hc
  have hsource : ∀ᶠ n in atTop, q n ∈ (globalPieceChart d a).source ∧
      Completion.ambientCore d (q n) ∈ e.source := by
    filter_upwards [horig] with n hn
    exact ⟨hn, hamb n⟩
  have hcoords : Tendsto (fun n => E (q n)) atTop (𝓝 (E p)) :=
    ((globalPieceChart d a).continuousAt_extend (I := 𝓡∂ 4) ha).tendsto.comp hq
  have hrange : ∀ᶠ n in atTop, E (q n) ∈ range (𝓡∂ 4) := by
    filter_upwards [horig] with n hn
    have hs : q n ∈ E.source := by
      simpa [E, OpenPartialHomeomorph.extend_source] using hn
    exact (globalPieceChart d a).extend_target_subset_range ((E.map_source hs))
  exact outer_boundary_frame_positive_of_chart_sequence d P r hr a ha
    he hp hsource hcoords hrange

-- Remaining verification: all three geometric facts now have explicit proofs,
-- but their elaboration, q subtype simplification, the local-instance matching
-- in `A.outer_charts`, and dependent rewriting of hRay in the earlier lemma
-- require the owner's registered Lean run. There is no asserted kernel PASS.

-- INNER BOUNDARY SECTION: symmetric original inner collar construction.
private theorem inner_negative_sequence_weighted_positive {K : Representative}
    (d : ImmersedDisk K) (P : InnerPositivePatch d) (r : UnitS3) (hr : r ∈ P.angular)
    (n : ℕ) (a : GlobalBlowupPieces d)
    (ha : (innerNegativeCore d ⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
      collarBoundaryApproach_negative_time d n⟩ : GlobalBlowup d) ∈
        (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := (innerNegativeCore d ⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
      collarBoundaryApproach_negative_time d n⟩ : GlobalBlowup d)
    let e := CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d)
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ e.source →
    0 < coefficientSign P.sign * coreChartWeightedJacobian d a e
      (((globalPieceChart d a).extend (𝓡∂ 4)) p) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro he hp
  let t := collarNegativeTime d (collarBoundaryApproach d n)
  let ht := collarBoundaryApproach_negative_time d n
  let p : GlobalBlowup d := innerNegativeCore d ⟨(r, t), ht⟩
  let e := CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d)
  obtain ⟨v, hv⟩ := original_positive_frame_exists d p
  have hβ := pushedCoreChartForm_positive_every_original_frame d p v hv a ha
  obtain ⟨k, hk, hRay⟩ := inner_patch_negative_core_ray d P r hr t ht a ha
  have hid : Completion.ambientCore d p = Completion.innerSeam d (r, t) := by
    simpa [p, CompletionAmbientSmoothAtlas.ambientInteriorMap] using
      inner_negative_identification d (⟨(r, t), ht⟩ : NegativeSeam d)
  have hα : 0 < completionChartForm d P.sign e (Completion.ambientCore d p)
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) := by
    rw [← hid] at hRay
    rw [hRay]
    simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using mul_pos hk hβ
  exact original_frame_positive_implies_weighted_core_chart_sign d p a e P.sign
    ha he hp v hv hα

-- This lemma is the continuity/nonzero endgame. The hseq_* arguments are
-- geometric sequence facts, not orientation assumptions. They remain to be
-- supplied from innerCollarBoundaryApproach_tendsto and openness/continuity
-- of the original and completion charts; see notes below.
private theorem inner_boundary_frame_positive_of_chart_sequence {K : Representative}
    (d : ImmersedDisk K) (P : InnerPositivePatch d) (r : UnitS3) (hr : r ∈ P.angular)
    (a : GlobalBlowupPieces d)
    (ha : globalInnerCollar d (r, globalCollarTimeZero d) ∈ (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := globalInnerCollar d (r, globalCollarTimeZero d)
    let e := CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d)
    let q := fun n : ℕ => (innerNegativeCore d
      ⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
        collarBoundaryApproach_negative_time d n⟩ : GlobalBlowup d)
    let E := (globalPieceChart d a).extend (𝓡∂ 4)
    e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) →
    Completion.ambientCore d p ∈ e.source →
    (∀ᶠ n in atTop, q n ∈ (globalPieceChart d a).source ∧
      Completion.ambientCore d (q n) ∈ e.source) →
    Tendsto (fun n => E (q n)) atTop (𝓝 (E p)) →
    (∀ᶠ n in atTop, E (q n) ∈ range (𝓡∂ 4)) →
    ∀ v : Fin 4 → TangentSpace (𝓡∂ 4) p, Completion.PositiveAmbientFrame d p v →
      0 < completionChartForm d P.sign e (Completion.ambientCore d p)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro he hp hsource hcoords hrange v hv
  let p := globalInnerCollar d (r, globalCollarTimeZero d)
  let e := CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d)
  let q : ℕ → GlobalBlowup d := fun n => innerNegativeCore d
    ⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
      collarBoundaryApproach_negative_time d n⟩
  let E := (globalPieceChart d a).extend (𝓡∂ 4)
  have hwithin : Tendsto (fun n => E (q n)) atTop (𝓝[range (𝓡∂ 4)] (E p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcoords, hrange⟩
  have hcont := coreChartWeightedJacobian_continuousWithinAt d p a e ha he hp
  have hlim : Tendsto (fun n => coefficientSign P.sign * coreChartWeightedJacobian d a e (E (q n)))
      atTop (𝓝 (coefficientSign P.sign * coreChartWeightedJacobian d a e (E p))) :=
    tendsto_const_nhds.mul ((show Tendsto (coreChartWeightedJacobian d a e)
      (𝓝[range (𝓡∂ 4)] (E p)) (𝓝 (coreChartWeightedJacobian d a e (E p))) from hcont).comp hwithin)
  have hnonneg : 0 ≤ coefficientSign P.sign * coreChartWeightedJacobian d a e (E p) := by
    apply ge_of_tendsto hlim
    filter_upwards [hsource] with n hn
    exact le_of_lt (inner_negative_sequence_weighted_positive d P r hr n a hn.1 he hn.2)
  have hsign : coefficientSign P.sign ≠ 0 := by
    unfold coefficientSign
    split_ifs <;> norm_num
  have hnz : coefficientSign P.sign * coreChartWeightedJacobian d a e (E p) ≠ 0 :=
    mul_ne_zero hsign (coreChartWeightedJacobian_ne_zero d p a e ha he hp)
  have hpos : 0 < coefficientSign P.sign * coreChartWeightedJacobian d a e (E p) :=
    lt_of_le_of_ne hnonneg (Ne.symm hnz)
  exact weighted_core_chart_sign_implies_original_frame_positive d p a e P.sign
    ha he hp hpos v hv

-- Outstanding concrete supply (not proved or assumed globally):
-- 1. Show q n = globalInnerCollar d (r, collarBoundaryApproach d n) by
--    unfolding innerNegativeCore, negativeCollarMap, compactSeamTime and
--    collarNegativeTime; use subtype extensionality where necessary.
-- 2. Thus q tends to p by innerCollarBoundaryApproach_tendsto; original chart
--    open_source and ha yield eventual original-source membership. Its
--    extend continuousAt at p gives hcoords and extend_target_subset_range
--    gives hrange. Exact continuousAt lemma/API needs checking.
-- 3. Ambient chart he is supplied by the actual ambient atlas membership of
--    innerSeamChart; hp follows inner_collar_exact_seam at time zero and
--    inner_sample_chart_covers_full_time using P.angular_in_chart hr.
--    The same full-time coverage + inner_negative_identification supplies
--    the second part of hsource for every n.
-- No fresh global positive orientation or positive Jacobian input is used.


-- Supply the remaining geometric inputs to the endgame above. This is actual
-- code, still NOT ELABORATED. All helpers preserve original collar values.
private theorem inner_negative_sequence_eq_original_collar {K : Representative}
    (d : ImmersedDisk K) (r : UnitS3) (n : ℕ) :
    (innerNegativeCore d ⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
      collarBoundaryApproach_negative_time d n⟩ : GlobalBlowup d) =
      globalInnerCollar d (r, collarBoundaryApproach d n) := by
  change globalInnerCollar d (r, Completion.compactSeamTime d
    (collarNegativeTime d (collarBoundaryApproach d n))
      (le_of_lt (collarBoundaryApproach_negative_time d n))) = _
  congr 1
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [Completion.compactSeamTime, collarNegativeTime]

private theorem inner_boundary_frame_positive_actual {K : Representative}
    (d : ImmersedDisk K) (P : InnerPositivePatch d) (r : UnitS3) (hr : r ∈ P.angular)
    (a : GlobalBlowupPieces d)
    (ha : globalInnerCollar d (r, globalCollarTimeZero d) ∈ (globalPieceChart d a).source) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    let p := globalInnerCollar d (r, globalCollarTimeZero d)
    let e := CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d)
    ∀ v : Fin 4 → TangentSpace (𝓡∂ 4) p, Completion.PositiveAmbientFrame d p v →
      0 < completionChartForm d P.sign e (Completion.ambientCore d p)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  let p := globalInnerCollar d (r, globalCollarTimeZero d)
  let e := CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d)
  let E := (globalPieceChart d a).extend (𝓡∂ 4)
  let q : ℕ → GlobalBlowup d := fun n => innerNegativeCore d
    ⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
      collarBoundaryApproach_negative_time d n⟩
  have he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) :=
    A.inner_charts (P.centre, seamSampleTime d)
  have hrchart : r ∈ (chartAt (Model 3) P.centre).source := P.angular_in_chart hr
  have hp : Completion.ambientCore d p ∈ e.source := by
    have hc := inner_sample_chart_covers_full_time d P.centre r
      (collarNegativeTime d (globalCollarTimeZero d)) hrchart
    rw [inner_collar_exact_seam] at hc
    exact hc
  have hq : Tendsto q atTop (𝓝 p) := by
    have h := innerCollarBoundaryApproach_tendsto d r
    simpa only [q, p, inner_negative_sequence_eq_original_collar] using h
  have horig : ∀ᶠ n in atTop, q n ∈ (globalPieceChart d a).source :=
    hq ((globalPieceChart d a).open_source.mem_nhds ha)
  have hamb : ∀ n, Completion.ambientCore d (q n) ∈ e.source := by
    intro n
    have hc := inner_sample_chart_covers_full_time d P.centre r
      (collarNegativeTime d (collarBoundaryApproach d n)) hrchart
    have hi : Completion.ambientCore d (q n) = Completion.innerSeam d
        (r, collarNegativeTime d (collarBoundaryApproach d n)) := by
      simpa [q, CompletionAmbientSmoothAtlas.ambientInteriorMap] using
        inner_negative_identification d
          (⟨(r, collarNegativeTime d (collarBoundaryApproach d n)),
            collarBoundaryApproach_negative_time d n⟩ : NegativeSeam d)
    simpa only [hi] using hc
  have hsource : ∀ᶠ n in atTop, q n ∈ (globalPieceChart d a).source ∧
      Completion.ambientCore d (q n) ∈ e.source := by
    filter_upwards [horig] with n hn
    exact ⟨hn, hamb n⟩
  have hcoords : Tendsto (fun n => E (q n)) atTop (𝓝 (E p)) :=
    ((globalPieceChart d a).continuousAt_extend (I := 𝓡∂ 4) ha).tendsto.comp hq
  have hrange : ∀ᶠ n in atTop, E (q n) ∈ range (𝓡∂ 4) := by
    filter_upwards [horig] with n hn
    have hs : q n ∈ E.source := by
      simpa [E, OpenPartialHomeomorph.extend_source] using hn
    exact (globalPieceChart d a).extend_target_subset_range ((E.map_source hs))
  exact inner_boundary_frame_positive_of_chart_sequence d P r hr a ha
    he hp hsource hcoords hrange

-- Remaining verification: all three geometric facts now have explicit proofs,
-- but their elaboration, q subtype simplification, the local-instance matching
-- in `A.inner_charts`, and dependent rewriting of hRay in the earlier lemma
-- require the owner's registered Lean run. There is no asserted kernel PASS.

/- Candidate fragment: insert after original_frame_positive_implies_weighted_core_chart_sign.
   Unverified: no native Lean execution. This constructs an actual pointwise core
   region, but does not claim it is open or that it completes the covering. -/

private def interiorPatchOriginalChart {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) : GlobalBlowupPieces d :=
  Classical.choose ((original_atlas_applied d).1 u.val)

private theorem interiorPatchOriginalChart_source {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) :
    u.val ∈ (globalPieceChart d (interiorPatchOriginalChart d u)).source :=
  Classical.choose_spec ((original_atlas_applied d).1 u.val)

private def interiorPatchSign {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) : ℝ :=
  referenceChartSign d u.val (CompletionAmbientSmoothAtlas.coreInteriorChart d u)

/-- This is an explicitly defined actual set, not a supplied orientation witness. -/
private def interiorPatchDomain {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) : Set (InteriorCarrier 4 (GlobalBlowup d)) :=
  {v | v.val ∈ (globalPieceChart d (interiorPatchOriginalChart d u)).source ∧
    CompletionAmbientSmoothAtlas.ambientInteriorMap d v ∈
      (CompletionAmbientSmoothAtlas.coreInteriorChart d u).source ∧
    0 < coefficientSign (interiorPatchSign d u) *
      coreChartWeightedJacobian d (interiorPatchOriginalChart d u)
        (CompletionAmbientSmoothAtlas.coreInteriorChart d u)
        (((globalPieceChart d (interiorPatchOriginalChart d u)).extend (𝓡∂ 4)) v.val)}

private theorem interiorPatchDomain_centre {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) : u ∈ interiorPatchDomain d u := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  let e := CompletionAmbientSmoothAtlas.coreInteriorChart d u
  let a := interiorPatchOriginalChart d u
  have ha : u.val ∈ (globalPieceChart d a).source := interiorPatchOriginalChart_source d u
  have he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) := A.core_charts u
  have hs : Completion.ambientCore d u.val ∈ e.source := ambient_core_chart_source d u
  have hv : Completion.PositiveAmbientFrame d u.val (selectedOriginalPositiveFrame d u.val) :=
    selectedOriginalPositiveFrame_positive d u.val
  have hf : 0 < completionChartForm d (interiorPatchSign d u) e (Completion.ambientCore d u.val)
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) u.val
        (selectedOriginalPositiveFrame d u.val i)) := by
    rw [completionChartForm_apply]
    change 0 < coefficientSign (referenceChartSign d u.val e) * _
    simpa only [referenceChartSign, coefficientSign_idempotent] using
      referenceChartSign_positive d u.val e he hs
  have hw := original_frame_positive_implies_weighted_core_chart_sign d u.val a e
    (interiorPatchSign d u) ha he hs (selectedOriginalPositiveFrame d u.val) hv hf
  exact ⟨ha, hs, hw⟩

/-- Every original positive frame remains positive, throughout the actual
    pointwise region. No additional orientation assumption is used. -/
private theorem interiorPatchDomain_positive {K : Representative} (d : ImmersedDisk K)
    (u v : InteriorCarrier 4 (GlobalBlowup d)) (hv : v ∈ interiorPatchDomain d u) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∀ w : Fin 4 → TangentSpace (𝓡∂ 4) v.val, Completion.PositiveAmbientFrame d v.val w →
      0 < completionChartForm d (interiorPatchSign d u)
        (CompletionAmbientSmoothAtlas.coreInteriorChart d u) (Completion.ambientCore d v.val)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) v.val (w i)) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  exact weighted_core_chart_sign_implies_original_frame_positive d v.val
    (interiorPatchOriginalChart d u) (CompletionAmbientSmoothAtlas.coreInteriorChart d u)
    (interiorPatchSign d u) hv.1 (A.core_charts u) hv.2.1 hv.2.2

/-- The actual local chart form is on the positive original ray at each point
    of the explicitly defined region. -/
private theorem interiorPatchDomain_core_ray {K : Representative} (d : ImmersedDisk K)
    (u v : InteriorCarrier 4 (GlobalBlowup d)) (hv : v ∈ interiorPatchDomain d u) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∃ k : ℝ, 0 < k ∧
      completionChartForm d (interiorPatchSign d u)
        (CompletionAmbientSmoothAtlas.coreInteriorChart d u) (Completion.ambientCore d v.val) =
      k • pushedCoreChartForm d (interiorPatchOriginalChart d u) v.val := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  let w := selectedOriginalPositiveFrame d v.val
  have hw := selectedOriginalPositiveFrame_positive d v.val
  have hleft := interiorPatchDomain_positive d u v hv w hw
  have hright := pushedCoreChartForm_positive_every_original_frame d v.val w hw
    (interiorPatchOriginalChart d u) hv.1
  exact topForms_positive_proportional _ _ _ hleft hright



/-- Openness follows from the actual within-half-space continuity, composed
    with the actual extended original chart on its source. -/
private theorem interiorPatchDomain_open {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) : IsOpen (interiorPatchDomain d u) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  let a := interiorPatchOriginalChart d u
  let e := CompletionAmbientSmoothAtlas.coreInteriorChart d u
  let E := (globalPieceChart d a).extend (𝓡∂ 4)
  let S : Set (InteriorCarrier 4 (GlobalBlowup d)) :=
    {v | v.val ∈ (globalPieceChart d a).source}
  have hS : IsOpen S := (globalPieceChart d a).open_source.preimage continuous_subtype_val
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have ha : v.val ∈ (globalPieceChart d a).source := hv.1
  have he : Completion.ambientCore d v.val ∈ e.source := hv.2.1
  have hEsource : v.val ∈ E.source := by
    simpa [E, OpenPartialHomeomorph.extend_source] using ha
  have hE : ContinuousAt (fun w : InteriorCarrier 4 (GlobalBlowup d) => E w.val) v :=
    ((globalPieceChart d a).continuousAt_extend (I := 𝓡∂ 4) ha).comp
      continuous_subtype_val.continuousAt
  have hmap : MapsTo (fun w : InteriorCarrier 4 (GlobalBlowup d) => E w.val) S (range (𝓡∂ 4)) := by
    intro w hw
    have hw' : w.val ∈ E.source := by
      simpa [S, E, OpenPartialHomeomorph.extend_source] using hw
    exact (globalPieceChart d a).extend_target_subset_range (E.map_source hw')
  have hjac : ContinuousWithinAt (coreChartWeightedJacobian d a e) (range (𝓡∂ 4)) (E v.val) :=
    coreChartWeightedJacobian_continuousWithinAt d v.val a e ha (A.core_charts u) he
  have hW : ContinuousAt (fun w : InteriorCarrier 4 (GlobalBlowup d) =>
      coreChartWeightedJacobian d a e (E w.val)) v := by
    exact (ContinuousWithinAt.comp
      (f := fun w : InteriorCarrier 4 (GlobalBlowup d) => E w.val) (x := v) (s := S)
      hjac hE.continuousWithinAt hmap).continuousAt (hS.mem_nhds ha)
  have hpos : ∀ᶠ w : InteriorCarrier 4 (GlobalBlowup d) in 𝓝 v,
      0 < coefficientSign (interiorPatchSign d u) * coreChartWeightedJacobian d a e (E w.val) :=
    ((continuousAt_const.mul hW).tendsto) (isOpen_Ioi.mem_nhds hv.2.2)
  have hsrc : ∀ᶠ w : InteriorCarrier 4 (GlobalBlowup d) in 𝓝 v,
      CompletionAmbientSmoothAtlas.ambientInteriorMap d w ∈ e.source :=
    ((CompletionAmbientSmoothAtlas.ambientInteriorMap_open d).continuous.continuousAt.tendsto)
      (e.open_source.mem_nhds hv.2.1)
  filter_upwards [hS.mem_nhds ha, hsrc, hpos] with w hw hwe hwp
  exact ⟨hw, hwe, hwp⟩

private def interiorPatchOpen {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) : Set (Completion.Ambient d) :=
  CompletionAmbientSmoothAtlas.ambientInteriorMap d '' interiorPatchDomain d u

private theorem interiorPatchOpen_isOpen {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) : IsOpen (interiorPatchOpen d u) :=
  (CompletionAmbientSmoothAtlas.ambientInteriorMap_open d).isOpenMap _ (interiorPatchDomain_open d u)

private theorem interiorPatchOpen_contains_centre {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) :
    CompletionAmbientSmoothAtlas.ambientInteriorMap d u ∈ interiorPatchOpen d u :=
  ⟨u, interiorPatchDomain_centre d u, rfl⟩

private theorem interiorPatchOpen_subset_source {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) :
    interiorPatchOpen d u ⊆ (CompletionAmbientSmoothAtlas.coreInteriorChart d u).source := by
  rintro _ ⟨v, hv, rfl⟩
  exact hv.2.1

private theorem interiorPatchOpen_smooth {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∀ q : Completion.Ambient d,
      ContDiffOn ℝ ∞ (fun x : Model 4 => completionChartForm d (interiorPatchSign d u)
        (CompletionAmbientSmoothAtlas.coreInteriorChart d u)
        ((extChartAt (𝓡 4) q).symm x) (chartFrame q x))
        ((extChartAt (𝓡 4) q).target ∩ (extChartAt (𝓡 4) q).symm ⁻¹' interiorPatchOpen d u) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  exact completionChartForm_refinement_smooth d _ _ _ (A.core_charts u) (interiorPatchOpen_subset_source d u)

private theorem interiorPatchOpen_nonzero {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) (q : Completion.Ambient d) (hq : q ∈ interiorPatchOpen d u) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    completionChartForm d (interiorPatchSign d u) (CompletionAmbientSmoothAtlas.coreInteriorChart d u) q ≠ 0 := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  exact completionChartForm_nonzero d _ _ q (A.core_charts u) (interiorPatchOpen_subset_source d u hq)

/- All of the above remains unverified Lean code; in particular test subtype
   topology, coercions around E, and ContinuousWithinAt.comp elaboration.
   Core–core and core–seam overlap assembly remains to be connected. -/

/- Unverified candidate, to follow interior_patch_candidate. -/

private theorem interior_outer_overlap_negative {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) (a : UnitS3 × Completion.SeamTime d)
    (h : CompletionAmbientSmoothAtlas.ambientInteriorMap d u = Completion.outerSeam d a) : (a.2 : ℝ) < 0 := by
  by_cases ht : (a.2 : ℝ) ≤ 0
  · have he : Completion.ambientCore d u.val = Completion.ambientCore d
        (globalOuterCollar d (a.1, Completion.compactSeamTime d a.2 ht)) := by
      simpa [CompletionAmbientSmoothAtlas.ambientInteriorMap, Completion.outerSeam, dif_pos ht] using h
    have hv := (completion_core_embeddings d).1.injective he
    have hn : ¬(𝓡∂ 4).IsBoundaryPoint u.val :=
      ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint u.val).mp u.property
    have hz : (a.2 : ℝ) ≠ 0 := by
      intro hzero
      apply hn
      rw [hv, globalOuterCollar_boundary_iff_zero]
      simp [Completion.compactSeamTime, hzero]
    exact lt_of_le_of_ne ht hz
  · have he : Completion.core (Completion.AmbientBoundary d) u.val =
        Completion.endMap (Completion.AmbientBoundary d)
          (Completion.outerBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ht)⟩) := by
      simpa [CompletionAmbientSmoothAtlas.ambientInteriorMap, Completion.outerSeam, dif_neg ht,
        Completion.ambientCore, Completion.outerEnd, Completion.ambientEnd] using h
    have htzero := (core_eq_end_iff (Completion.AmbientBoundary d) _ _).mp he |>.2
    have htzero' := congrArg Subtype.val htzero
    have : (a.2 : ℝ) = 0 := by simpa [Completion.endTimeZero] using htzero'
    exact False.elim (ht (le_of_eq this))

private theorem interior_inner_overlap_negative {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) (a : UnitS3 × Completion.SeamTime d)
    (h : CompletionAmbientSmoothAtlas.ambientInteriorMap d u = Completion.innerSeam d a) : (a.2 : ℝ) < 0 := by
  by_cases ht : (a.2 : ℝ) ≤ 0
  · have he : Completion.ambientCore d u.val = Completion.ambientCore d
        (globalInnerCollar d (a.1, Completion.compactSeamTime d a.2 ht)) := by
      simpa [CompletionAmbientSmoothAtlas.ambientInteriorMap, Completion.innerSeam, dif_pos ht] using h
    have hv := (completion_core_embeddings d).1.injective he
    have hn : ¬(𝓡∂ 4).IsBoundaryPoint u.val :=
      ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint u.val).mp u.property
    have hz : (a.2 : ℝ) ≠ 0 := by
      intro hzero
      apply hn
      rw [hv, globalInnerCollar_boundary_iff_zero]
      simp [Completion.compactSeamTime, hzero]
    exact lt_of_le_of_ne ht hz
  · have he : Completion.core (Completion.AmbientBoundary d) u.val =
        Completion.endMap (Completion.AmbientBoundary d)
          (Completion.innerBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ht)⟩) := by
      simpa [CompletionAmbientSmoothAtlas.ambientInteriorMap, Completion.innerSeam, dif_neg ht,
        Completion.ambientCore, Completion.innerEndMap, Completion.ambientEnd] using h
    have htzero := (core_eq_end_iff (Completion.AmbientBoundary d) _ _).mp he |>.2
    have htzero' := congrArg Subtype.val htzero
    have : (a.2 : ℝ) = 0 := by simpa [Completion.endTimeZero] using htzero'
    exact False.elim (ht (le_of_eq this))

/-- Any two actual interior patches give the same positive ray on their overlap. -/
private theorem interiorPatches_positive_overlap {K : Representative} (d : ImmersedDisk K)
    (u₁ u₂ : InteriorCarrier 4 (GlobalBlowup d)) (q : Completion.Ambient d)
    (h₁ : q ∈ interiorPatchOpen d u₁) (h₂ : q ∈ interiorPatchOpen d u₂) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∃ k : ℝ, 0 < k ∧
      completionChartForm d (interiorPatchSign d u₁) (CompletionAmbientSmoothAtlas.coreInteriorChart d u₁) q =
      k • completionChartForm d (interiorPatchSign d u₂) (CompletionAmbientSmoothAtlas.coreInteriorChart d u₂) q := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  obtain ⟨v₁, hv₁, rfl⟩ := h₁
  obtain ⟨v₂, hv₂, heq⟩ := h₂
  have hv : v₂ = v₁ := (CompletionAmbientSmoothAtlas.ambientInteriorMap_open d).injective heq
  subst v₂
  let w := selectedOriginalPositiveFrame d v₁.val
  have hw := selectedOriginalPositiveFrame_positive d v₁.val
  have hpos₁ := interiorPatchDomain_positive d u₁ v₁ hv₁ w hw
  have hpos₂ := interiorPatchDomain_positive d u₂ v₁ hv₂ w hw
  exact topForms_positive_proportional _ _ _ hpos₁ hpos₂

/-- Actual interior and outer tube overlaps occur only at negative time;
    there both forms are positive on the same original positive frame. -/
private theorem interior_outer_positive_overlap {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) (P : OuterPositivePatch d) (q : Completion.Ambient d)
    (hu : q ∈ interiorPatchOpen d u) (hp : q ∈ outerPositiveTube d P) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∃ k : ℝ, 0 < k ∧
      completionChartForm d (interiorPatchSign d u) (CompletionAmbientSmoothAtlas.coreInteriorChart d u) q =
      k • completionChartForm d P.sign
        (CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d)) q := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  obtain ⟨v, hv, rfl⟩ := hu
  obtain ⟨⟨r, t⟩, ⟨hr, _⟩, hq⟩ := hp
  have hq' : CompletionAmbientSmoothAtlas.ambientInteriorMap d v = Completion.outerSeam d (r, t) := hq.symm
  have ht : (t : ℝ) < 0 := interior_outer_overlap_negative d v (r, t) hq'
  let z : NegativeSeam d := ⟨(r, t), ht⟩
  have hz := outer_negative_identification d z
  have hvz : v = outerNegativeCore d z :=
    (CompletionAmbientSmoothAtlas.ambientInteriorMap_open d).injective (hq'.trans hz.symm)
  subst v
  let w := selectedOriginalPositiveFrame d (outerNegativeCore d z).val
  have hw := selectedOriginalPositiveFrame_positive d (outerNegativeCore d z).val
  have hi := interiorPatchDomain_positive d u (outerNegativeCore d z) hv w hw
  have ha : (outerNegativeCore d z : GlobalBlowup d) ∈
      (globalPieceChart d (interiorPatchOriginalChart d u)).source := hv.1
  have hpush := pushedCoreChartForm_positive_every_original_frame d (outerNegativeCore d z).val
    w hw (interiorPatchOriginalChart d u) ha
  obtain ⟨k, hk, hray⟩ := outer_patch_negative_core_ray d P r hr t ht (interiorPatchOriginalChart d u) ha
  rw [← hz] at hray
  change completionChartForm d P.sign
      (CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d))
      (Completion.ambientCore d (outerNegativeCore d z).val) =
    k • pushedCoreChartForm d (interiorPatchOriginalChart d u) (outerNegativeCore d z).val at hray
  have hs : 0 < completionChartForm d P.sign
      (CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d))
      (Completion.ambientCore d (outerNegativeCore d z).val)
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d)
        (outerNegativeCore d z).val (w i)) := by
    rw [hray]
    simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using mul_pos hk hpush
  exact topForms_positive_proportional _ _ _ hi hs

/-- Actual interior and inner tube overlaps occur only at negative time;
    there both forms are positive on the same original positive frame. -/
private theorem interior_inner_positive_overlap {K : Representative} (d : ImmersedDisk K)
    (u : InteriorCarrier 4 (GlobalBlowup d)) (P : InnerPositivePatch d) (q : Completion.Ambient d)
    (hu : q ∈ interiorPatchOpen d u) (hp : q ∈ innerPositiveTube d P) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∃ k : ℝ, 0 < k ∧
      completionChartForm d (interiorPatchSign d u) (CompletionAmbientSmoothAtlas.coreInteriorChart d u) q =
      k • completionChartForm d P.sign
        (CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d)) q := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  obtain ⟨v, hv, rfl⟩ := hu
  obtain ⟨⟨r, t⟩, ⟨hr, _⟩, hq⟩ := hp
  have hq' : CompletionAmbientSmoothAtlas.ambientInteriorMap d v = Completion.innerSeam d (r, t) := hq.symm
  have ht : (t : ℝ) < 0 := interior_inner_overlap_negative d v (r, t) hq'
  let z : NegativeSeam d := ⟨(r, t), ht⟩
  have hz := inner_negative_identification d z
  have hvz : v = innerNegativeCore d z :=
    (CompletionAmbientSmoothAtlas.ambientInteriorMap_open d).injective (hq'.trans hz.symm)
  subst v
  let w := selectedOriginalPositiveFrame d (innerNegativeCore d z).val
  have hw := selectedOriginalPositiveFrame_positive d (innerNegativeCore d z).val
  have hi := interiorPatchDomain_positive d u (innerNegativeCore d z) hv w hw
  have ha : (innerNegativeCore d z : GlobalBlowup d) ∈
      (globalPieceChart d (interiorPatchOriginalChart d u)).source := hv.1
  have hpush := pushedCoreChartForm_positive_every_original_frame d (innerNegativeCore d z).val
    w hw (interiorPatchOriginalChart d u) ha
  obtain ⟨k, hk, hray⟩ := inner_patch_negative_core_ray d P r hr t ht (interiorPatchOriginalChart d u) ha
  rw [← hz] at hray
  change completionChartForm d P.sign
      (CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d))
      (Completion.ambientCore d (innerNegativeCore d z).val) =
    k • pushedCoreChartForm d (interiorPatchOriginalChart d u) (innerNegativeCore d z).val at hray
  have hs : 0 < completionChartForm d P.sign
      (CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d))
      (Completion.ambientCore d (innerNegativeCore d z).val)
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d)
        (innerNegativeCore d z).val (w i)) := by
    rw [hray]
    simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using mul_pos hk hpush
  exact topForms_positive_proportional _ _ _ hi hs

/-- A certificate packages an actual top form together with the original core
positivity. Its existence is the open N1–N6 construction, not an input. -/
private structure AmbientCert {K : Representative} (d : ImmersedDisk K) where
  orientation : let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    SmoothOrientation (n := 4) (Completion.Ambient d)
  core_positive : let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ∀ (p : GlobalBlowup d) (v : Fin 4 → TangentSpace (𝓡∂ 4) p),
      Completion.PositiveAmbientFrame d p v →
      0 < orientation.topForm (Completion.ambientCore d p)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i))

/- Candidate B104 assembly. Insert after AmbientCert and all candidate patch
   lemmas. No new axioms, no external orientation/certificate assumptions.
   No native Lean execution or kernel validation has been performed. -/

private abbrev PositiveCoverIndex {K : Representative} (d : ImmersedDisk K) :=
  InteriorCarrier 4 (GlobalBlowup d) ⊕ (OuterPositivePatch d ⊕ InnerPositivePatch d)

private def positiveCoverU {K : Representative} (d : ImmersedDisk K) :
    PositiveCoverIndex d → Set (Completion.Ambient d)
  | .inl u => interiorPatchOpen d u
  | .inr (.inl P) => outerPositiveTube d P
  | .inr (.inr P) => innerPositiveTube d P

private def positiveCoverChart {K : Representative} (d : ImmersedDisk K) :
    PositiveCoverIndex d → OpenPartialHomeomorph (Completion.Ambient d) (Model 4)
  | .inl u => CompletionAmbientSmoothAtlas.coreInteriorChart d u
  | .inr (.inl P) => CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d)
  | .inr (.inr P) => CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d)

private def positiveCoverSign {K : Representative} (d : ImmersedDisk K) : PositiveCoverIndex d → ℝ
  | .inl u => interiorPatchSign d u
  | .inr (.inl P) => P.sign
  | .inr (.inr P) => P.sign

private def positiveCoverForm {K : Representative} (d : ImmersedDisk K)
    (i : PositiveCoverIndex d) (q : Completion.Ambient d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ContinuousAlternatingMap ℝ (TangentSpace (𝓡 4) q) ℝ (Fin 4) :=
  completionChartForm d (positiveCoverSign d i) (positiveCoverChart d i) q

private theorem positiveCover_open {K : Representative} (d : ImmersedDisk K) :
    ∀ i, IsOpen (positiveCoverU d i) := by
  rintro (u | P | P)
  · exact interiorPatchOpen_isOpen d u
  · exact outer_positive_tube_open d P
  · exact inner_positive_tube_open d P

private theorem positiveCover_covers {K : Representative} (d : ImmersedDisk K) :
    Set.univ ⊆ ⋃ i, positiveCoverU d i := by
  intro q _
  rcases (completion_chart_cover d).1 q with h | h | h
  · obtain ⟨p, hp, rfl⟩ := h
    let u : InteriorCarrier 4 (GlobalBlowup d) :=
      ⟨p, ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint p).mpr hp⟩
    exact Set.mem_iUnion.mpr ⟨.inl u, interiorPatchOpen_contains_centre d u⟩
  · obtain ⟨⟨s, t⟩, rfl⟩ := h
    obtain ⟨P, hP⟩ := outer_positive_tubes_cover d s t
    exact Set.mem_iUnion.mpr ⟨.inr (.inl P), hP⟩
  · obtain ⟨⟨s, t⟩, rfl⟩ := h
    obtain ⟨P, hP⟩ := inner_positive_tubes_cover d s t
    exact Set.mem_iUnion.mpr ⟨.inr (.inr P), hP⟩

private theorem positiveCover_chart_maximal {K : Representative} (d : ImmersedDisk K) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∀ i, positiveCoverChart d i ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  rintro (u | P | P)
  · exact A.core_charts u
  · exact A.outer_charts (P.centre, seamSampleTime d)
  · exact A.inner_charts (P.centre, seamSampleTime d)

private theorem positiveCover_subchart {K : Representative} (d : ImmersedDisk K) :
    ∀ i, positiveCoverU d i ⊆ (positiveCoverChart d i).source := by
  rintro (u | P | P)
  · exact interiorPatchOpen_subset_source d u
  · exact outer_positive_tube_subset_chart d P
  · exact inner_positive_tube_subset_chart d P

private theorem positiveCover_nonzero {K : Representative} (d : ImmersedDisk K) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∀ i q, q ∈ positiveCoverU d i → positiveCoverForm d i q ≠ 0 := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro i q hq
  exact completionChartForm_nonzero d (positiveCoverChart d i) (positiveCoverSign d i) q
    (positiveCover_chart_maximal d i) (positiveCover_subchart d i hq)

private theorem positiveCover_smooth {K : Representative} (d : ImmersedDisk K) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∀ i (a : Completion.Ambient d), ContDiffOn ℝ ∞
      (fun x : Model 4 => positiveCoverForm d i ((extChartAt (𝓡 4) a).symm x) (chartFrame a x))
      ((extChartAt (𝓡 4) a).target ∩ (extChartAt (𝓡 4) a).symm ⁻¹' positiveCoverU d i) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  intro i
  exact completionChartForm_refinement_smooth d (positiveCoverChart d i) (positiveCoverSign d i)
    (positiveCoverU d i) (positiveCover_chart_maximal d i) (positiveCover_subchart d i)

private theorem positiveRay_symm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {x y : V} (h : ∃ k : ℝ, 0 < k ∧ x = k • y) : ∃ k : ℝ, 0 < k ∧ y = k • x := by
  obtain ⟨k, hk, rfl⟩ := h
  refine ⟨k⁻¹, inv_pos.mpr hk, ?_⟩
  rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hk), one_smul]

private theorem positiveCover_overlap {K : Representative} (d : ImmersedDisk K) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∀ i j q, q ∈ positiveCoverU d i → q ∈ positiveCoverU d j →
      ∃ k : ℝ, 0 < k ∧ positiveCoverForm d i q = k • positiveCoverForm d j q := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  dsimp only
  rintro (u | P | P) (v | Q | Q) q hi hj
  · exact interiorPatches_positive_overlap d u v q hi hj
  · exact interior_outer_positive_overlap d u Q q hi hj
  · exact interior_inner_positive_overlap d u Q q hi hj
  · change ∃ k : ℝ, 0 < k ∧
      completionChartForm d P.sign (CompletionAmbientSmoothAtlas.outerSeamChart d (P.centre, seamSampleTime d)) q =
        k • completionChartForm d (interiorPatchSign d v) (CompletionAmbientSmoothAtlas.coreInteriorChart d v) q
    obtain ⟨k, hk, heq⟩ := interior_outer_positive_overlap d v P q hj hi
    refine ⟨k⁻¹, inv_pos.mpr hk, ?_⟩
    rw [heq, smul_smul, inv_mul_cancel₀ (ne_of_gt hk), one_smul]
  · exact outer_positive_tubes_overlap d P Q q hi hj
  · exfalso
    obtain ⟨x, _, hx⟩ := hi
    obtain ⟨y, _, hy⟩ := hj
    exact (Set.disjoint_left.mp (seam_ranges_disjoint d)) ⟨x, hx⟩ ⟨y, hy⟩
  · change ∃ k : ℝ, 0 < k ∧
      completionChartForm d P.sign (CompletionAmbientSmoothAtlas.innerSeamChart d (P.centre, seamSampleTime d)) q =
        k • completionChartForm d (interiorPatchSign d v) (CompletionAmbientSmoothAtlas.coreInteriorChart d v) q
    obtain ⟨k, hk, heq⟩ := interior_inner_positive_overlap d v P q hj hi
    refine ⟨k⁻¹, inv_pos.mpr hk, ?_⟩
    rw [heq, smul_smul, inv_mul_cancel₀ (ne_of_gt hk), one_smul]
  · exfalso
    obtain ⟨x, _, hx⟩ := hj
    obtain ⟨y, _, hy⟩ := hi
    exact (Set.disjoint_left.mp (seam_ranges_disjoint d)) ⟨x, hx⟩ ⟨y, hy⟩
  · exact inner_positive_tubes_overlap d P Q q hi hj

/-- Every original positive frame has an actual covering local form that
    evaluates positively. Boundary points use the proved actual boundary
    theorem, not an assumed extension of negative-time positivity. -/
private theorem positiveCover_core_positive_witness {K : Representative} (d : ImmersedDisk K)
    (p : GlobalBlowup d) (v : Fin 4 → TangentSpace (𝓡∂ 4) p)
    (hv : Completion.PositiveAmbientFrame d p v) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    letI := A.manifold
    ∃ i : PositiveCoverIndex d, Completion.ambientCore d p ∈ positiveCoverU d i ∧
      0 < positiveCoverForm d i (Completion.ambientCore d p)
        (fun j => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v j)) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  by_cases hb : p ∈ Completion.AmbientBoundary d
  · change p ∈ (𝓡∂ 4).boundary (GlobalBlowup d) at hb
    rw [global_boundary_collar_ends d] at hb
    rcases hb with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · obtain ⟨P, hP⟩ := outer_positive_patch_exists d s
      have hs : s ∈ P.angular := by simpa [hP] using P.centre_mem
      obtain ⟨a, ha⟩ := (original_atlas_applied d).1 (globalOuterCollar d (s, globalCollarTimeZero d))
      refine ⟨.inr (.inl P), ?_, ?_⟩
      · have h := outer_positive_tube_contains d P s (collarNegativeTime d (globalCollarTimeZero d)) hs
        rw [outer_collar_exact_seam] at h
        exact h
      · exact outer_boundary_frame_positive_actual d P s hs a ha v hv
    · obtain ⟨P, hP⟩ := inner_positive_patch_exists d s
      have hs : s ∈ P.angular := by simpa [hP] using P.centre_mem
      obtain ⟨a, ha⟩ := (original_atlas_applied d).1 (globalInnerCollar d (s, globalCollarTimeZero d))
      refine ⟨.inr (.inr P), ?_, ?_⟩
      · have h := inner_positive_tube_contains d P s (collarNegativeTime d (globalCollarTimeZero d)) hs
        rw [inner_collar_exact_seam] at h
        exact h
      · exact inner_boundary_frame_positive_actual d P s hs a ha v hv
  · let u : InteriorCarrier 4 (GlobalBlowup d) :=
      ⟨p, ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint p).mpr hb⟩
    refine ⟨.inl u, interiorPatchOpen_contains_centre d u, ?_⟩
    exact interiorPatchDomain_positive d u u (interiorPatchDomain_centre d u) v hv

/-- Actual subordinate smooth partition and B104 gluing, with the complete
    original core positive-frame clause. Candidate only; not Lean checked. -/
private theorem ambientCert_exists_candidate {K : Representative} (d : ImmersedDisk K) :
    Nonempty (AmbientCert d) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  letI : T2Space (Completion.Ambient d) := (CompletionAttachTopology.completed_original_spaces d).1
  letI : SecondCountableTopology (Completion.Ambient d) :=
    (CompletionAttachTopology.completed_original_spaces d).2.1
  obtain ⟨ρ, hρ⟩ := actual_subordinate_partition d (positiveCoverU d)
    (positiveCover_open d) (positiveCover_covers d)
  obtain ⟨o, ho, hpositive⟩ := PositiveTopFormGluing.gluing
    (positiveCoverU d) (positiveCover_open d) (positiveCover_covers d) ρ hρ
    (positiveCoverForm d) (positiveCover_nonzero d) (positiveCover_overlap d) (positiveCover_smooth d)
  refine ⟨⟨o, ?_⟩⟩
  dsimp only
  intro p v hv
  obtain ⟨i, hi, hlocal⟩ := positiveCover_core_positive_witness d p v hv
  exact hpositive (Completion.ambientCore d p) i hi _ hlocal

/- Gaps / verification boundary:
 * This is candidate code, not a Lean declaration established by execution.
 * The actual inputs are other pending candidates: interiorPatchDomain_open and
   its dependent interval/map coercions; interior-overlap negative-time and
   dependent rewriting; and both original boundary actual proofs, all of which
   must be elaborated and kernel-checked as part of the owner run.
 * Check sum nested pattern elaboration, Set.range equality directions,
   SmoothOrientation chart instances, universes and boundary dependent rfl.
 * No local completion or B104 success is asserted here. -/

/-- Consumer side only: this does not assert that a certificate exists. -/
private theorem cert_core {K : Representative} (d : ImmersedDisk K) (c : AmbientCert d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    letI := A.charts
    ∀ (p : GlobalBlowup d) (v : Fin 4 → TangentSpace (𝓡∂ 4) p),
      Completion.PositiveAmbientFrame d p v →
      0 < c.orientation.topForm (Completion.ambientCore d p)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) :=
  c.core_positive

/-- The actual signed cover and B104 gluing provide the certificate with
all original core-positive-frame conclusions. -/
private theorem ambientCert_exists : ∀ {K : Representative} (d : ImmersedDisk K),
    Nonempty (AmbientCert d) := by
  intro K d
  exact ambientCert_exists_candidate d

/-- Actual Data contract: the orientation is the projection of the certificate
constructed internally from the original inputs. -/
noncomputable def ambientOrientationData :
    ∀ {K : Representative} (d : ImmersedDisk K),
      let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
      letI := A.charts
      SmoothOrientation (n := 4) (Completion.Ambient d) :=
  fun {K} d => (Classical.choice (ambientCert_exists d)).orientation

/-- Original positive-frame conclusion for every original core and boundary
point, using exactly the chosen certificate. -/
theorem ambientOrientation_core :
    ∀ {K : Representative} (d : ImmersedDisk K),
      let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
      letI := A.charts
      ∀ (p : GlobalBlowup d) (v : Fin 4 → TangentSpace (𝓡∂ 4) p),
        Completion.PositiveAmbientFrame d p v →
        0 < (ambientOrientationData d).topForm (Completion.ambientCore d p)
          (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) p (v i)) := by
  intro K d
  exact (Classical.choice (ambientCert_exists d)).core_positive

/-- The entire dependent function is exactly the certificate choice
projection, with all input types explicit. -/
theorem ambientOrientation_full_value :
    @ambientOrientationData =
      (fun (K : Representative) (d : ImmersedDisk K) =>
        (Classical.choice (ambientCert_exists d)).orientation) := rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B107:WHOLES_ATTEMPTED:NOT_PASS"; e.flush

run_cmd do let e ← IO.getStderr; e.putStrLn "B94A:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.CompletionAmbientOrientation

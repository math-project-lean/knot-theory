import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets

abbrev DerivRow (j : ℕ) (P F : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin j => P) F

section FiniteJetOperations
variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Only the actually used Taylor coefficients participate in this finite
ordered composition. In particular its inputs do not require any higher jets. -/
def finiteOrderedTaylorJet (j : ℕ)
    (p : (∀ i : Fin (j + 1), DerivRow i E F) ×
      (∀ i : Fin (j + 1), DerivRow i F G)) : DerivRow j E G :=
  ∑ c : OrderedFinpartition j,
    c.compAlongOrderedFinpartition (p.2 ⟨c.length, Nat.lt_succ_of_le c.length_le⟩)
      (fun i => p.1 ⟨c.partSize i, Nat.lt_succ_of_le (c.partSize_le i)⟩)

theorem continuous_finiteOrderedTaylorJet (j : ℕ) :
    Continuous (finiteOrderedTaylorJet (E := E) (F := F) (G := G) j) := by
  unfold finiteOrderedTaylorJet
  refine continuous_finsetSum _ (fun c _ => ?_)
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  change Continuous (fun p : (∀ i : Fin (j + 1), DerivRow i E F) ×
      (∀ i : Fin (j + 1), DerivRow i F G) =>
    B (p.2 ⟨c.length, Nat.lt_succ_of_le c.length_le⟩)
      (fun i => p.1 ⟨c.partSize i, Nat.lt_succ_of_le (c.partSize_le i)⟩))
  have hB := B.analyticOnNhd_uncurry_of_multilinear (s := Set.univ)
  have hBC : Continuous (fun p : (DerivRow c.length F G) ×
        (∀ i : Fin c.length, DerivRow (c.partSize i) E F) => B p.1 p.2) :=
    continuous_iff_continuousAt.mpr fun p => (hB p (Set.mem_univ p)).continuousAt
  let JP := (∀ i : Fin (j + 1), DerivRow i E F) × (∀ i : Fin (j + 1), DerivRow i F G)
  have ho : Continuous (fun p : JP => p.2 ⟨c.length, Nat.lt_succ_of_le c.length_le⟩) :=
    (continuous_apply (A := fun i : Fin (j + 1) => DerivRow i F G)
      ⟨c.length, Nat.lt_succ_of_le c.length_le⟩).comp continuous_snd
  have hi : Continuous (fun p : JP => fun i : Fin c.length =>
      p.1 ⟨c.partSize i, Nat.lt_succ_of_le (c.partSize_le i)⟩) :=
    continuous_pi fun i =>
      (continuous_apply (A := fun l : Fin (j + 1) => DerivRow l E F)
        ⟨c.partSize i, Nat.lt_succ_of_le (c.partSize_le i)⟩).comp continuous_fst
  exact hBC.comp (ho.prodMk hi)

theorem iteratedFDeriv_comp_exact_finiteOrderedTaylorJet
    {inner : E → F} {outer : F → G} {x : E} (j : ℕ)
    (hInner : ContDiffAt ℝ ∞ inner x) (hOuter : ContDiffAt ℝ ∞ outer (inner x)) :
    iteratedFDeriv ℝ j (outer ∘ inner) x =
      finiteOrderedTaylorJet j
        (fun i => iteratedFDeriv ℝ i inner x,fun i => iteratedFDeriv ℝ i outer (inner x)) := by
  rw [iteratedFDeriv_comp hOuter hInner (show (j : ℕ∞ω) ≤ ∞ by simp)]
  rfl

/-- A smooth ambient germ restricted to an arbitrary true affine parameter
row. There is no norm differentiability requirement for the direction row. -/
theorem higherJet_comp_affine_on_its_actual_open_germ
    (j : ℕ) (f : F → G) (O : Set F) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (a : F) (L : E →L[ℝ] F) (c : E) (hc : a + L c ∈ O) :
    iteratedFDeriv ℝ j (fun y => f (a + L y)) c =
      (iteratedFDeriv ℝ j f (a + L c)).compContinuousLinearMap (fun _ => L) := by
  let U : Set F := (fun y : F => a + y) ⁻¹' O
  let v : F → G := fun y => f (a + y)
  have hU : IsOpen U := hO.preimage (continuous_const.add continuous_id)
  have hV : ContDiffOn ℝ ∞ v U :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hx => hx)
  have hPre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hx : L c ∈ U := hc
  have hxc : c ∈ L ⁻¹' U := hx
  have h := L.iteratedFDerivWithin_comp_right hV hU.uniqueDiffOn hPre.uniqueDiffOn hx
    (show (j : ℕ∞ω) ≤ ∞ by simp)
  have he₁ : iteratedFDerivWithin ℝ j (v ∘ L) (L ⁻¹' U) c =
      iteratedFDeriv ℝ j (v ∘ L) c := by
    rw [← iteratedFDerivWithin_univ]
    exact iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.mpr (hPre.mem_nhds hxc)) j
  have he₂ : iteratedFDerivWithin ℝ j v U (L c) = iteratedFDeriv ℝ j v (L c) := by
    rw [← iteratedFDerivWithin_univ]
    exact iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.mpr (hU.mem_nhds hx)) j
  rw [he₁,he₂] at h
  change iteratedFDeriv ℝ j (fun y => f (a + L y)) c =
    (iteratedFDeriv ℝ j (fun y => f (a + y)) (L c)).compContinuousLinearMap (fun _ => L) at h
  rwa [iteratedFDeriv_comp_add_left] at h

/-- Fully typed homogeneous pullback of the genuine order-`j` coefficient
jet. Giving the domain and range as parameters avoids reconstructing the
ambient matrix operator typeclass under a giant physical telescope. -/
def actualHomogeneousLinearPullback (j : ℕ) (D : DerivRow j F G) (L : E →L[ℝ] F) :
    DerivRow j E G :=
  D.compContinuousLinearMap (fun _ => L)

theorem continuous_actual_homogeneous_linear_pullback (j : ℕ) :
    Continuous (fun p : (DerivRow j F G) × (E →L[ℝ] F) =>
      p.1.compContinuousLinearMap (fun _ => p.2)) := by
  let L := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin j => E) (fun _ : Fin j => F) G
  change Continuous (fun p : (DerivRow j F G) × (E →L[ℝ] F) => L (fun _ => p.2) p.1)
  exact (L.cont.comp (continuous_pi fun _ => continuous_snd)).clm_apply continuous_fst

end FiniteJetOperations

private theorem actual_closed_disk_set_isCompact : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
  have hEq : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  rw [hEq]
  exact isCompact_closedBall (0 : ℂ) 1

private theorem actual_closed_disk_compact : CompactSpace ActualDisk :=
  isCompact_iff_compactSpace.mp actual_closed_disk_set_isCompact
attribute [local instance] actual_closed_disk_compact

private theorem finiteDependent_uniform_on {X I0 : Type*} [Fintype I0]
    {F0 : I0 → Type*} [∀ i, PseudoMetricSpace (F0 i)] {S : Set X}
    {u : X → ∀ i, F0 i} {un : ℕ → X → ∀ i, F0 i}
    (h : ∀ i, TendstoUniformlyOn (fun n x => un n x i) (fun x => u x i) atTop S) :
    TendstoUniformlyOn un u atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Filter.eventually_all.mpr (fun i =>
    Metric.tendstoUniformlyOn_iff.mp (h i) ε hε)] with n hn x hx
  exact (dist_pi_lt_iff hε).2 (fun i => hn i x hx)

/-- The actual ambient profile realization associated to the original
intrinsic class, sampled through any specified finite derivative order. -/
def actualProfileJetObservation {K : Representative} {r : ℕ} (j : ℕ)
    (G : ActualFixedArityCylinder K r) : C(ActualProfileChart r,DerivRow j (ActualProfiles r) ℝ) :=
  ⟨fun M => iteratedFDeriv ℝ j G.profileRealization.scalar M.val,
    (G.profileRealization.smooth.continuous_iteratedFDeriv (by simp)).comp continuous_subtype_val⟩

structure ActualHigherCompactCylinderObservations {K : Representative} {r : ℕ}
    (k : ℕ) (Gn : ℕ → ActualFixedArityCylinder K r) (G : ActualFixedArityCylinder K r) : Prop where
  curves : ∀ i : Fin r, Tendsto (fun n => actualTimeTangentObservation (Gn n).tori i) atTop
    (𝓝 (actualTimeTangentObservation G.tori i))
  density : Tendsto (fun n => actualSignedDiskObservation (Gn n)) atTop
    (𝓝 (actualSignedDiskObservation G))
  profileJets : ∀ j : ℕ, j ≤ k → Tendsto (fun n => actualProfileJetObservation j (Gn n)) atTop
    (𝓝 (actualProfileJetObservation j G))


open private uniformly_postcompose_at_compact_image native_uniform_pair_on
  native_uniform_congr_on_eventually uniform_profile_evaluation_at_same_compact_points
  native_cylinder_endpoints_are_in_actual_profile_chart actual_matrix_profile_chart_is_compact
  uniform_read_of_compact_continuous_maps integral_eq_original_closed_disk_of_zero from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability

local instance actualMatrixCoefficientNormedGroup : NormedAddCommGroup MatrixCoefficientPath := inferInstance
local instance actualMatrixCoefficientNormedSpace : NormedSpace ℝ MatrixCoefficientPath := inferInstance

abbrev NativeParameters (m : ℕ) := Fin m → ℝ

/-- At a true strict smallness point of the common chronological subdivision,
the original endpoint agrees on a neighborhood, not just at the base point,
with the same smooth coefficient endpoint on each native affine row. -/
theorem actual_native_endpoint_is_a_smooth_affine_subdivision_germ
    (K : Representative) (r m : ℕ) (G : ActualFixedArityCylinder K r)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (z : ActualDisk)
    (c : NativeParameters m) (h : ℝ) (b : ℕ) (hh : 0 < h) (hb : (b : ℝ) * h = 1)
    (hs : ∀ i : Fin r, |h| * ‖originalOperatorAffineRow G.tori A V i c z‖ < 1) :
    let B := fun (i : Fin r) (y : NativeParameters m) =>
      originalOperatorAffineRow G.tori A V i y z
    let L := fun i : Fin r => originalOperatorDirectionRow G.tori V i z
    let U := nativeCylinderEndpoint G A V z
    ContDiffAt ℝ ∞ U c ∧ ∀ (j : ℕ) (i : Fin r),
      (ContinuousLinearMap.proj i : ActualProfiles r →L[ℝ] Matrix2).compContinuousMultilinearMap
        (iteratedFDeriv ℝ j U c) =
      actualHomogeneousLinearPullback j
        (iteratedFDeriv ℝ j (fun a : MatrixCoefficientPath => subdivisionEndpoint h a b) (B i c))
        (L i) := by
  intro B L U
  let a := fun i : Fin r => (actualAffineDiskReads G.tori A V i z).1
  have hRow (i : Fin r) : B i = fun y => a i + L i y := by
    funext y
    exact (actual_affine_disk_reads_native_exact K r m G.tori A V i y z).1.trans
      (congrArg (fun l : DirectionRows m => a i + l y)
        (actual_affine_disk_reads_native_exact K r m G.tori A V i y z).2).symm
  have hRowSmooth (i : Fin r) : ContDiff ℝ ∞ (B i) := by
    rw [hRow]
    exact contDiff_const.add (L i).contDiff
  let E := fun x : MatrixCoefficientPath => subdivisionEndpoint h x b
  let O : Set MatrixCoefficientPath := {x | |h| * ‖x‖ < 1}
  have hO : IsOpen O := isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  have hE : ContDiffOn ℝ ∞ E O := fun x hx =>
    (subdivisionEndpoint_contDiffAt h x hx b).contDiffWithinAt
  have hGerm : U =ᶠ[𝓝 c] (fun y i => E (B i y)) := by
    have hP (i : Fin r) : ∀ᶠ y in 𝓝 c, |h| * ‖B i y‖ < 1 :=
      (hO.preimage (hRowSmooth i).continuous).mem_nhds (hs i)
    filter_upwards [Filter.eventually_all.mpr hP] with y hy
    exact funext (actual_native_cylinder_has_its_true_endpoint_jet_on_one_subdivision
      K r m G A V z y h b hh hb hy).1
  have hQS : ContDiffAt ℝ ∞ (fun y i => E (B i y)) c := by
    apply contDiffAt_pi.mpr
    intro i
    exact ((hE _ (hs i)).contDiffAt (hO.mem_nhds (hs i))).comp c (hRowSmooth i).contDiffAt
  have hQS' : ContDiffAt ℝ ∞ U c := hQS.congr_of_eventuallyEq hGerm
  refine ⟨hQS',?_⟩
  intro j i
  let proj : ActualProfiles r →L[ℝ] Matrix2 := ContinuousLinearMap.proj i
  rw [← proj.iteratedFDeriv_comp_left hQS' (show (j : ℕ∞ω) ≤ ∞ by simp)]
  have h1 : (proj ∘ U) =ᶠ[𝓝 c] (fun y => E (B i y)) := hGerm.mono fun y hy =>
    congrFun hy i
  rw [(h1.iteratedFDeriv ℝ j).self_of_nhds]
  rw [hRow i]
  exact higherJet_comp_affine_on_its_actual_open_germ j E O hO hE (a i) (L i) c
    (by rw [← congrFun (hRow i) c]; exact hs i)

/-- Native endpoint higher jets are compared in the actual multilinear
operator norm, not after fixing any one list of parameter vectors. -/
theorem the_native_compact_cylinder_endpoint_has_its_uniform_higher_affine_jets
    (K : Representative) (r m : ℕ) (Gn : ℕ → ActualFixedArityCylinder K r)
    (G : ActualFixedArityCylinder K r)
    (hT : ∀ i : Fin r, Tendsto (fun n => actualTimeTangentObservation (Gn n).tori i) atTop
      (𝓝 (actualTimeTangentObservation G.tori i)))
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (S : Set (NativeParameters m)) (hS : IsCompact S) (j : ℕ) :
    let W := S ×ˢ (Set.univ : Set ActualDisk)
    let U := fun p : ActualParamDisk m => iteratedFDeriv ℝ j (nativeCylinderEndpoint G A V p.2) p.1
    let Un := fun n (p : ActualParamDisk m) =>
      iteratedFDeriv ℝ j (nativeCylinderEndpoint (Gn n) A V p.2) p.1
    ContinuousOn U W ∧ TendstoUniformlyOn Un U atTop W := by
  intro W U Un
  have hW : IsCompact W := hS.prod isCompact_univ
  let B := fun (i : Fin r) (q : ActualParamDisk m) => originalOperatorAffineRow G.tori A V i q.1 q.2
  let Bn := fun n (i : Fin r) (q : ActualParamDisk m) =>
    originalOperatorAffineRow (Gn n).tori A V i q.1 q.2
  let L := fun (i : Fin r) (q : ActualParamDisk m) => originalOperatorDirectionRow G.tori V i q.2
  let Ln := fun n (i : Fin r) (q : ActualParamDisk m) =>
    originalOperatorDirectionRow (Gn n).tori V i q.2
  have hRows (i : Fin r) := actual_native_affine_samples_on_one_compact_parameter_set K r m
    (fun n => (Gn n).tori) G.tori hT A V S hS i
  obtain ⟨b,h,hh,hb,hsmall,hsmalln,_hEnd,hDeriv⟩ :=
    original_whole_native_affine_tuple_has_one_subdivision K r m
      (fun n => (Gn n).tori) G.tori hT A V S hS
  let d := iteratedFDeriv ℝ j (fun a : MatrixCoefficientPath => subdivisionEndpoint h a b)
  let e : ActualParamDisk m → Fin r → DerivRow j (NativeParameters m) Matrix2 :=
    fun q i => (d (B i q)).compContinuousLinearMap (fun _ => L i q)
  let en : ℕ → ActualParamDisk m → Fin r → DerivRow j (NativeParameters m) Matrix2 :=
    fun n q i => (d (Bn n i q)).compContinuousLinearMap (fun _ => Ln n i q)
  have hcD (i : Fin r) : ContinuousOn (fun q => d (B i q)) W := by
    let O : Set MatrixCoefficientPath := {x | |h| * ‖x‖ < 1}
    have hi : ContinuousOn d O := fun x hx =>
      ((subdivisionEndpoint_contDiffAt h x hx b).continuousAt_iteratedFDeriv
        (k := j) (by simp)).continuousWithinAt
    exact hi.comp (hRows i).1.continuousOn (fun q hq => hsmall q hq i)
  have hcL (i : Fin r) : Continuous (L i) := (hRows i).2.1.comp continuous_snd
  have htD (i : Fin r) :
      TendstoUniformlyOn (fun n q => d (Bn n i q)) (fun q => d (B i q)) atTop W := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hDeriv j) ε hε] with n hn q hq
    exact hn (q,i) ⟨hq,Set.mem_univ i⟩
  have htL (i : Fin r) : TendstoUniformlyOn (fun n q => Ln n i q) (L i) atTop W := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp (hRows i).2.2.2 ε hε] with n hn q hq
    exact hn q.2
  let C := fun p : (DerivRow j MatrixCoefficientPath Matrix2) × (DirectionRows m) =>
    p.1.compContinuousLinearMap (fun _ => p.2)
  have hCc : Continuous C := continuous_actual_homogeneous_linear_pullback j
  have hc : ContinuousOn e W := continuousOn_pi.mpr fun i =>
    hCc.comp_continuousOn ((hcD i).prodMk (hcL i).continuousOn)
  have ht : TendstoUniformlyOn en e atTop W := by
    apply finiteDependent_uniform_on
    intro i
    exact uniformly_postcompose_at_compact_image hW ((hcD i).prodMk (hcL i).continuousOn)
      (native_uniform_pair_on (htD i) (htL i)) C (fun _ _ => hCc.continuousAt)
  let Q : (Fin r → DerivRow j (NativeParameters m) Matrix2) ≃ₗᵢ[ℝ]
      DerivRow j (NativeParameters m) (ActualProfiles r) :=
    ContinuousMultilinearMap.piₗᵢ ℝ (fun _ : Fin j => NativeParameters m)
  have hEq (q : ActualParamDisk m) (hq : q ∈ W) : U q = Q (e q) := by
    have h := (actual_native_endpoint_is_a_smooth_affine_subdivision_germ
      K r m G A V q.2 q.1 h b hh hb (hsmall q hq)).2 j
    apply ContinuousMultilinearMap.ext
    intro v
    funext i
    exact congrArg (fun g : DerivRow j (NativeParameters m) Matrix2 => g v) (h i)
  have hEqn : ∀ᶠ n in atTop, ∀ q ∈ W, Un n q = Q (en n q) := by
    filter_upwards [hsmalln] with n hn q hq
    have h := (actual_native_endpoint_is_a_smooth_affine_subdivision_germ
      K r m (Gn n) A V q.2 q.1 h b hh hb (hn q hq)).2 j
    apply ContinuousMultilinearMap.ext
    intro v
    funext i
    exact congrArg (fun g : DerivRow j (NativeParameters m) Matrix2 => g v) (h i)
  exact ⟨(Q.continuous.comp_continuousOn hc).congr (fun q hq => hEq q hq),
    native_uniform_congr_on_eventually hEq hEqn (Q.isometry.uniformContinuous.comp_tendstoUniformlyOn ht)⟩

/-- Every disk slice remains the original holonomy at all parameter values:
this single-atom smoothness uses an actual local chronological subdivision at
each point, and never assumes differentiability of an arbitrary model. -/
theorem the_native_original_cylinder_endpoint_is_smooth_at_each_closed_disk_slice
    (K : Representative) (r m : ℕ) (G : ActualFixedArityCylinder K r)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (z : ActualDisk) :
    ContDiff ℝ ∞ (nativeCylinderEndpoint G A V z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro c
  obtain ⟨b,h,hh,hb,hs,_,_,_⟩ :=
    original_whole_native_affine_tuple_has_one_subdivision K r m (fun _ => G.tori) G.tori
      (fun _ => tendsto_const_nhds) A V {c} isCompact_singleton
  exact (actual_native_endpoint_is_a_smooth_affine_subdivision_germ
    K r m G A V z c h b hh hb (hs (c,z) ⟨Set.mem_singleton c,Set.mem_univ z⟩)).1


def actualNativeClassRow {K : Representative} {r m : ℕ} (G : ActualFixedArityCylinder K r)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (z : ActualDisk) (c : NativeParameters m) : ℝ :=
  G.profileRealization.scalar (nativeCylinderEndpoint G A V z c)

def actualNativeSignedClassRow {K : Representative} {r m : ℕ} (G : ActualFixedArityCylinder K r)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (z : ActualDisk) (c : NativeParameters m) : ℝ :=
  actualSignedDiskObservation G z * actualNativeClassRow G A V z c

theorem actualNativeClassRow_smooth {K : Representative} {r m : ℕ}
    (G : ActualFixedArityCylinder K r) (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (z : ActualDisk) : ContDiff ℝ ∞ (actualNativeClassRow G A V z) :=
  G.profileRealization.smooth.comp
    (the_native_original_cylinder_endpoint_is_smooth_at_each_closed_disk_slice K r m G A V z)

theorem actualNativeSignedClassRow_smooth {K : Representative} {r m : ℕ}
    (G : ActualFixedArityCylinder K r) (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (z : ActualDisk) : ContDiff ℝ ∞ (actualNativeSignedClassRow G A V z) :=
  contDiff_const.mul (actualNativeClassRow_smooth G A V z)

theorem actualNativeSignedClassRow_jet_eq {K : Representative} {r m : ℕ}
    (G : ActualFixedArityCylinder K r) (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (z : ActualDisk) (c : NativeParameters m) (j : ℕ) :
    iteratedFDeriv ℝ j (actualNativeSignedClassRow G A V z) c =
      (actualSignedDiskObservation G z) • iteratedFDeriv ℝ j (actualNativeClassRow G A V z) c := by
  let L : ℝ →L[ℝ] ℝ := (actualSignedDiskObservation G z) • ContinuousLinearMap.id ℝ ℝ
  change iteratedFDeriv ℝ j (L ∘ actualNativeClassRow G A V z) c =
    (actualSignedDiskObservation G z) • iteratedFDeriv ℝ j (actualNativeClassRow G A V z) c
  rw [L.iteratedFDeriv_comp_left (actualNativeClassRow_smooth G A V z).contDiffAt
    (show (j : ℕ∞ω) ≤ ∞ by simp)]
  rfl

private theorem profile_jet_uniform_on_actual_chart
    {K : Representative} {r : ℕ} (Gn : ℕ → ActualFixedArityCylinder K r)
    (G : ActualFixedArityCylinder K r) (j : ℕ)
    (h : Tendsto (fun n => actualProfileJetObservation j (Gn n)) atTop
      (𝓝 (actualProfileJetObservation j G))) :
    TendstoUniformlyOn (fun n => iteratedFDeriv ℝ j (Gn n).profileRealization.scalar)
      (iteratedFDeriv ℝ j G.profileRealization.scalar) atTop {M | ‖M‖ ≤ 2} := by
  letI : CompactSpace (ActualProfileChart r) :=
    isCompact_iff_compactSpace.mp (actual_matrix_profile_chart_is_compact r)
  have hu := uniform_read_of_compact_continuous_maps h
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn M hM
  exact hn ⟨M,hM⟩

/-- All finite parameter jets of the signed scalar integrand are uniformly
read on the same compact product with the original entire closed disk. -/
theorem the_signed_original_class_rows_have_their_uniform_higher_affine_jets
    (K : Representative) (r m k : ℕ) (Gn : ℕ → ActualFixedArityCylinder K r)
    (G : ActualFixedArityCylinder K r) (ho : ActualHigherCompactCylinderObservations k Gn G)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (S : Set (NativeParameters m)) (hS : IsCompact S) (j : ℕ) (hj : j ≤ k) :
    let W := S ×ˢ (Set.univ : Set ActualDisk)
    let F := fun q : ActualParamDisk m => iteratedFDeriv ℝ j (actualNativeSignedClassRow G A V q.2) q.1
    let Fn := fun n (q : ActualParamDisk m) =>
      iteratedFDeriv ℝ j (actualNativeSignedClassRow (Gn n) A V q.2) q.1
    ContinuousOn F W ∧ TendstoUniformlyOn Fn F atTop W := by
  intro W F Fn
  have hW : IsCompact W := hS.prod isCompact_univ
  let H := fun q : ActualParamDisk m => nativeCylinderEndpoint G A V q.2 q.1
  let Hn := fun n (q : ActualParamDisk m) => nativeCylinderEndpoint (Gn n) A V q.2 q.1
  obtain ⟨hH,_hD,hHn,_hDn⟩ :=
    the_native_compact_cylinder_endpoint_and_its_affine_derivative_converge
      K r m Gn G ho.curves A V S hS
  let U := fun (q : ActualParamDisk m) (i : Fin (j+1)) =>
    iteratedFDeriv ℝ (i : ℕ) (nativeCylinderEndpoint G A V q.2) q.1
  let Un := fun n (q : ActualParamDisk m) (i : Fin (j+1)) =>
    iteratedFDeriv ℝ (i : ℕ) (nativeCylinderEndpoint (Gn n) A V q.2) q.1
  let P := fun (q : ActualParamDisk m) (i : Fin (j+1)) =>
    iteratedFDeriv ℝ (i : ℕ) G.profileRealization.scalar (H q)
  let Pn := fun n (q : ActualParamDisk m) (i : Fin (j+1)) =>
    iteratedFDeriv ℝ (i : ℕ) (Gn n).profileRealization.scalar (Hn n q)
  have hU (i : Fin (j+1)) := the_native_compact_cylinder_endpoint_has_its_uniform_higher_affine_jets
    K r m Gn G ho.curves A V S hS i
  have hProf (i : Fin (j+1)) :
      Continuous (iteratedFDeriv ℝ (i : ℕ) G.profileRealization.scalar) :=
    G.profileRealization.smooth.continuous_iteratedFDeriv (by simp)
  have hPr (i : Fin (j+1)) :
      TendstoUniformlyOn (fun n q => Pn n q i) (fun q => P q i) atTop W := by
    exact uniform_profile_evaluation_at_same_compact_points hW hH hHn
      (Filter.Eventually.of_forall fun n q _ =>
        native_cylinder_endpoints_are_in_actual_profile_chart (Gn n) A V q.2 q.1)
      (hProf i) (profile_jet_uniform_on_actual_chart Gn G i
        (ho.profileJets i ((Nat.le_of_lt_succ i.isLt).trans hj)))
  have hP0 : ContinuousOn P W := continuousOn_pi.mpr fun i => (hProf i).comp_continuousOn hH
  let T := fun q => finiteOrderedTaylorJet j (U q,P q)
  let Tn := fun n q => finiteOrderedTaylorJet j (Un n q,Pn n q)
  have hT0 : ContinuousOn T W :=
    (continuous_finiteOrderedTaylorJet j).comp_continuousOn
      ((continuousOn_pi.mpr (fun i => (hU i).1)).prodMk hP0)
  have hTn : TendstoUniformlyOn Tn T atTop W :=
    uniformly_postcompose_at_compact_image hW
      ((continuousOn_pi.mpr (fun i => (hU i).1)).prodMk hP0)
      (native_uniform_pair_on (finiteDependent_uniform_on (fun i => (hU i).2))
        (finiteDependent_uniform_on hPr))
      (finiteOrderedTaylorJet j) (fun _ _ => (continuous_finiteOrderedTaylorJet j).continuousAt)
  let R := fun q : ActualParamDisk m => actualSignedDiskObservation G q.2
  let Rn := fun n (q : ActualParamDisk m) => actualSignedDiskObservation (Gn n) q.2
  have hR : Continuous R := (actualSignedDiskObservation G).continuous.comp continuous_snd
  have hRn : TendstoUniformlyOn Rn R atTop W := by
    have hδ := uniform_read_of_compact_continuous_maps ho.density
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp hδ ε hε] with n hn q hq
    exact hn q.2
  let Smul := fun p : ℝ × DerivRow j (NativeParameters m) ℝ => p.1 • p.2
  have hSmul : Continuous Smul := continuous_fst.smul continuous_snd
  have hs0 : ContinuousOn (fun q => Smul (R q,T q)) W :=
    hSmul.comp_continuousOn (hR.continuousOn.prodMk hT0)
  have hsn : TendstoUniformlyOn (fun n q => Smul (Rn n q,Tn n q))
      (fun q => Smul (R q,T q)) atTop W :=
    uniformly_postcompose_at_compact_image hW (hR.continuousOn.prodMk hT0)
      (native_uniform_pair_on hRn hTn) Smul (fun _ _ => hSmul.continuousAt)
  have eqField (G0 : ActualFixedArityCylinder K r) (q : ActualParamDisk m) :
      iteratedFDeriv ℝ j (actualNativeSignedClassRow G0 A V q.2) q.1 =
        (actualSignedDiskObservation G0 q.2) • finiteOrderedTaylorJet j
          ((fun i => iteratedFDeriv ℝ (i : ℕ) (nativeCylinderEndpoint G0 A V q.2) q.1),
            (fun i => iteratedFDeriv ℝ (i : ℕ) G0.profileRealization.scalar (nativeCylinderEndpoint G0 A V q.2 q.1))) := by
    rw [actualNativeSignedClassRow_jet_eq]
    congr 1
    exact iteratedFDeriv_comp_exact_finiteOrderedTaylorJet j
      (the_native_original_cylinder_endpoint_is_smooth_at_each_closed_disk_slice K r m G0 A V q.2).contDiffAt
      G0.profileRealization.smooth.contDiffAt
  exact ⟨hs0.congr (fun q _ => eqField G q),
    native_uniform_congr_on_eventually (fun q _ => eqField G q)
      (Filter.Eventually.of_forall fun n q _ => eqField (Gn n) q) hsn⟩

theorem the_actual_signed_class_parameter_and_disk_jet_is_joint_continuous
    (K : Representative) (r m : ℕ)
    (G : ActualFixedArityCylinder K r) (A : SmoothConnection K)
    (V : Fin m → SmoothConnection K) (j : ℕ) :
    Continuous (fun p : ActualParamDisk m =>
      iteratedFDeriv ℝ j (actualNativeSignedClassRow G A V p.2) p.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let S := Metric.closedBall p.1 1
  have hS : IsCompact S := isCompact_closedBall p.1 1
  have ho : ActualHigherCompactCylinderObservations j (fun _ => G) G :=
    ⟨fun _ => tendsto_const_nhds,tendsto_const_nhds,fun _ _ => tendsto_const_nhds⟩
  have h := (the_signed_original_class_rows_have_their_uniform_higher_affine_jets
    K r m j (fun _ => G) G ho A V S hS j le_rfl).1
  have hNear : S ×ˢ (Set.univ : Set ActualDisk) ∈ 𝓝 p :=
    prod_mem_nhds (Metric.closedBall_mem_nhds _ zero_lt_one) univ_mem
  exact (h p ⟨Metric.mem_closedBall_self zero_le_one,Set.mem_univ _⟩).continuousAt hNear


section CompactBochnerTaylor
variable {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
variable [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [SecondCountableTopology Z]
variable [MeasurableSpace Z] [BorelSpace Z]
variable (μ : Measure Z) [IsFiniteMeasure μ]
variable (f : P → Z → ℝ)

private theorem continuous_actual_compact_integrable
    {F : Type*} [NormedAddCommGroup F] {g : Z → F} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (by
    change IsCompact (closure (Function.support g))
    exact isClosed_closure.isCompact)

/-- Fixed compact integration commutes with every *actual* parameter jet.
The local signed integrand need not be positive. The dominated derivative is
built at each order by taking the real norm maximum on the common compact
parameter-neighborhood × physical-variable compact. -/
theorem actual_compact_Bochner_integral_has_all_its_true_Taylor_rows
    (hf : ∀ z, ContDiff ℝ ∞ (fun c => f c z))
    (hJ : ∀ j : ℕ, Continuous (fun p : P × Z => iteratedFDeriv ℝ j (fun c => f c p.2) p.1)) :
    HasFTaylorSeriesUpTo ∞ (fun c => ∫ z, f c z ∂μ)
      (fun c j => ∫ z, iteratedFDeriv ℝ j (fun a => f a z) c ∂μ) := by
  let J := fun j (c : P) (z : Z) => iteratedFDeriv ℝ j (fun a => f a z) c
  let C := fun j : ℕ => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => P) ℝ
  have intJ (j : ℕ) (c : P) : Integrable (J j c) μ :=
    continuous_actual_compact_integrable μ
      ((hJ j).comp (continuous_const.prodMk continuous_id))
  have hd (j : ℕ) (c : P) :
      HasFDerivAt (fun a => ∫ z, J j a z ∂μ) (C j (∫ z, J (j+1) c z ∂μ)) c := by
    let D := fun (p : P × Z) => C j (J (j+1) p.1 p.2)
    let K := Metric.closedBall c 1 ×ˢ (Set.univ : Set Z)
    have hK : IsCompact K := (isCompact_closedBall c 1).prod isCompact_univ
    have hJNorm : Continuous (fun p : P × Z => ‖J (j+1) p.1 p.2‖) :=
      (show Continuous (fun x : DerivRow (j+1) P ℝ => ‖x‖) from continuous_norm).comp (hJ (j+1))
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hJNorm.continuousOn
    have hF (a : P) (z : Z) : HasFDerivAt (fun y => J j y z) (D (a,z)) a := by
      have hj : (j : ℕ∞ω) < ∞ := by
        change (((j : ℕ∞) : ℕ∞ω) < ((⊤ : ℕ∞) : ℕ∞ω))
        exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)
      have h0 := (hasFTaylorSeriesUpToOn_univ_iff.mpr (hf z).ftaylorSeries).fderivWithin
        j hj a (Set.mem_univ a)
      exact hasFDerivWithinAt_univ.mp h0
    have hDmeas : AEStronglyMeasurable (fun z => D (c,z)) μ := by
      change AEStronglyMeasurable (fun z => C j (J (j+1) c z)) μ
      exact (C j).continuous.comp_aestronglyMeasurable (intJ (j+1) c).aestronglyMeasurable
    have hb : ∀ᵐ z ∂μ, ∀ a ∈ Metric.closedBall c 1, ‖D (a,z)‖ ≤ M :=
      Filter.Eventually.of_forall fun z a ha =>
        calc
          ‖D (a,z)‖ = ‖J (j+1) a z‖ := (C j).norm_map _
          _ = ‖‖J (j+1) a z‖‖ := (Real.norm_of_nonneg (norm_nonneg _)).symm
          _ ≤ M := hM (a,z) ⟨ha,Set.mem_univ z⟩
    have hdom : Integrable (fun _ : Z => M) μ := integrable_const M
    have hHas : HasFDerivAt (fun a => ∫ z, J j a z ∂μ) (∫ z, D (c,z) ∂μ) c :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun a z => D (a,z))
      (Metric.closedBall_mem_nhds _ zero_lt_one)
      (Filter.Eventually.of_forall fun a => (intJ j a).aestronglyMeasurable)
      (intJ j c) hDmeas hb hdom
      (Filter.Eventually.of_forall fun z a _ => hF a z)
    have he : (∫ z, D (c,z) ∂μ) = C j (∫ z, J (j+1) c z ∂μ) := by
      let L : DerivRow (j+1) P ℝ →L[ℝ] (P →L[ℝ] DerivRow j P ℝ) :=
        (C j).toContinuousLinearEquiv.toContinuousLinearMap
      change (∫ z, L (J (j+1) c z) ∂μ) = L (∫ z, J (j+1) c z ∂μ)
      exact ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
        (E := DerivRow (j+1) P ℝ) (Fₗ := P →L[ℝ] DerivRow j P ℝ)
        (μ := μ) L (intJ (j+1) c)
    rwa [he] at hHas
  apply hasFTaylorSeriesUpToOn_univ_iff.mp
  refine ⟨?_,?_,?_⟩
  · intro c hc
    let L := continuousMultilinearCurryFin0 ℝ P ℝ
    change L (∫ z, J 0 c z ∂μ) = ∫ z, f c z ∂μ
    calc
      L (∫ z, J 0 c z ∂μ) = ∫ z, L (J 0 c z) ∂μ :=
        (L.toLinearIsometry.integral_comp_comm (μ := μ) (J 0 c)).symm
      _ = ∫ z, f c z ∂μ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro z
        change iteratedFDeriv ℝ 0 (fun a : P => f a z) c (0 : Fin 0 → P) = f c z
        rfl
  · intro j _ c _
    exact (hd j c).hasFDerivWithinAt
  · intro j _
    have hDiff : Differentiable ℝ (fun a => ∫ z, J j a z ∂μ) := fun c => (hd j c).differentiableAt
    exact hDiff.continuous.continuousOn

end CompactBochnerTaylor


private abbrev diskSet : Set ℂ := {z : ℂ | ‖z‖ ≤ 1}

private theorem actual_disk_set_compact : IsCompact diskSet :=
  isCompact_iff_compactSpace.mpr actual_closed_disk_compact

private def actualClosedDiskVolume : Measure ActualDisk :=
  (volume : Measure ℂ).comap Subtype.val

private instance finiteActualClosedDiskVolume : IsFiniteMeasure actualClosedDiskVolume :=
  ⟨by
    have hmass : actualClosedDiskVolume Set.univ = (volume : Measure ℂ) diskSet := by
      exact (comap_subtype_coe_apply (s := diskSet)
        actual_disk_set_compact.measurableSet (volume : Measure ℂ) (Set.univ : Set ↥diskSet)).trans
        (congrArg (volume : Measure ℂ) (by rw [Set.image_univ, Subtype.range_coe]))
    rw [hmass]
    exact actual_disk_set_compact.measure_lt_top⟩

private def zeroOutsideActualDisk {F : Type*} [Zero F] (f : ActualDisk → F) : ℂ → F :=
  fun z => if hz : ‖z‖ ≤ 1 then f ⟨z,hz⟩ else 0

private theorem actual_disk_subtype_integral_eq_setIntegral {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ActualDisk → F) :
    (∫ z : ActualDisk, f z ∂actualClosedDiskVolume) =
      ∫ z in diskSet, zeroOutsideActualDisk f z := by
  calc
    (∫ z : ActualDisk, f z ∂actualClosedDiskVolume) =
        ∫ z : ActualDisk, zeroOutsideActualDisk f z.val ∂actualClosedDiskVolume := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      change f z = zeroOutsideActualDisk f z.val
      rw [zeroOutsideActualDisk, dite_eq_left z.property]
    _ = ∫ z in diskSet, zeroOutsideActualDisk f z :=
      integral_subtype_comap (μ := (volume : Measure ℂ))
        actual_disk_set_compact.measurableSet (zeroOutsideActualDisk f)

private theorem actual_disk_zero_extended_integrable_restrict {F : Type*}
    [NormedAddCommGroup F] {f : ActualDisk → F} (h : Continuous f) :
    IntegrableOn (zeroOutsideActualDisk f) diskSet := by
  have hf : Integrable f actualClosedDiskVolume := continuous_actual_compact_integrable _ h
  have he : (fun z : ActualDisk => zeroOutsideActualDisk f z.val) = f := by
    funext z
    rw [zeroOutsideActualDisk,dif_pos z.property]
  have hm : actualClosedDiskVolume.map (Subtype.val : ActualDisk → ℂ) =
      (volume : Measure ℂ).restrict diskSet :=
    map_comap_subtype_coe actual_disk_set_compact.measurableSet volume
  rw [IntegrableOn, ← hm]
  apply ((MeasurableEmbedding.subtype_coe actual_disk_set_compact.measurableSet).integrable_map_iff).2
  change Integrable (fun z : ActualDisk => zeroOutsideActualDisk f z.val) actualClosedDiskVolume
  rw [he]
  exact hf

private theorem original_native_affine_scalar_is_the_same_closed_disk_integral
    {K : Representative} {r m : ℕ}
    (G : ActualFixedArityCylinder K r) (A : SmoothConnection K)
    (V : Fin m → SmoothConnection K) (c : NativeParameters m) :
    intrinsicValue G.toOriginal (affineConnection A V c) =
      ∫ z : ActualDisk, actualNativeSignedClassRow G A V z c ∂actualClosedDiskVolume := by
  have he :
      actualSignedOriginalRow G A V c = zeroOutsideActualDisk (fun z => actualNativeSignedClassRow G A V z c) := by
    funext z
    by_cases hz : ‖z‖ ≤ 1
    · simp only [actualSignedOriginalRow,intrinsicIntegrand,dite_eq_left hz,zeroOutsideActualDisk,
        actualNativeSignedClassRow,actualSignedDiskObservation,ContinuousMap.coe_mk,actualNativeClassRow]
      let U := intrinsicHolonomyTuple G.toOriginal (affineConnection A V c) z hz
      change G.signedDisk.density z * G.profile.scalar U =
        G.signedDisk.density z * G.profileRealization.scalar (fun i => (U i : Matrix2))
      rw [actual_captured_profile_realizes_the_native_class K r G U]
    · simp [actualSignedOriginalRow,intrinsicIntegrand,zeroOutsideActualDisk,hz]
  change (∫ z : ℂ, actualSignedOriginalRow G A V c z) = _
  rw [he, actual_disk_subtype_integral_eq_setIntegral]
  exact integral_eq_original_closed_disk_of_zero _
    (fun z hz => by simp [zeroOutsideActualDisk,hz])

/-- Exact physical higher signed integral, with no replacement of the original
closed disk measure or of the original intrinsic scalar function. -/
theorem original_native_affine_scalar_jet_is_the_actual_signed_closed_disk_integral
    (K : Representative) (r m : ℕ)
    (G : ActualFixedArityCylinder K r) (A : SmoothConnection K)
    (V : Fin m → SmoothConnection K) (c : NativeParameters m) (j : ℕ) :
    iteratedFDeriv ℝ j
      (fun a => intrinsicValue G.toOriginal (affineConnection A V a)) c =
    ∫ z in diskSet, zeroOutsideActualDisk
        (fun z => iteratedFDeriv ℝ j (actualNativeSignedClassRow G A V z) c) z := by
  have h := actual_compact_Bochner_integral_has_all_its_true_Taylor_rows actualClosedDiskVolume
    (fun c z => actualNativeSignedClassRow G A V z c)
    (actualNativeSignedClassRow_smooth G A V)
    (the_actual_signed_class_parameter_and_disk_jet_is_joint_continuous K r m G A V)
  rw [funext (original_native_affine_scalar_is_the_same_closed_disk_integral G A V),
    ← actual_disk_subtype_integral_eq_setIntegral]
  exact (h.eq_iteratedFDeriv (show (j : ℕ∞ω) ≤ ∞ by simp) c).symm

theorem the_same_original_cylinder_scalars_have_their_true_higher_compact_affine_jets
    (K : Representative) (r k : ℕ) (Gn : ℕ → ActualFixedArityCylinder K r)
    (G : ActualFixedArityCylinder K r) (ho : ActualHigherCompactCylinderObservations k Gn G)
    (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (S : Set (Fin m → ℝ)) (hS : IsCompact S) (j : ℕ) (hj : j ≤ k) :
    TendstoUniformlyOn
      (fun n => iteratedFDeriv ℝ j (fun c => intrinsicValue (Gn n).toOriginal (affineConnection A V c)))
      (iteratedFDeriv ℝ j (fun c => intrinsicValue G.toOriginal (affineConnection A V c))) atTop S := by
  let R := fun (H : ActualFixedArityCylinder K r) (c : NativeParameters m) =>
    zeroOutsideActualDisk (fun z => iteratedFDeriv ℝ j (actualNativeSignedClassRow H A V z) c)
  have hInt (H : ActualFixedArityCylinder K r) (c : NativeParameters m) :
      IntegrableOn (R H c) diskSet := by
    apply actual_disk_zero_extended_integrable_restrict
    exact (the_actual_signed_class_parameter_and_disk_jet_is_joint_continuous K r m H A V j).comp
      (continuous_const.prodMk continuous_id)
  have hF := (the_signed_original_class_rows_have_their_uniform_higher_affine_jets
    K r m k Gn G ho A V S hS j hj).2
  have h0 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ c ∈ S, ∀ z : ActualDisk,
      ‖R (Gn n) c z.val - R G c z.val‖ < ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF ε hε] with n hn c hc z
    simpa only [R,zeroOutsideActualDisk,dif_pos z.property,dist_eq_norm,norm_sub_rev]
      using hn (c,z) ⟨hc,Set.mem_univ _⟩
  have hs := the_actual_closed_disk_integral_preserves_its_uniform_observation_limit
    (R G) (fun n => R (Gn n)) (fun c _ => hInt G c) (fun n c _ => hInt (Gn n) c) h0
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hs ε hε] with n hn c hc
  rw [dist_eq_norm,original_native_affine_scalar_jet_is_the_actual_signed_closed_disk_integral K r m G A V c j,
    original_native_affine_scalar_jet_is_the_actual_signed_closed_disk_integral K r m (Gn n) A V c j,
    norm_sub_rev]
  exact hn c hc

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets

import KnotHolonomy.ContractRevision20261021.ScalarNativeJets
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor

/-!
UNVERIFIED DRAFT. Scalar normal-cover propagation for the literal trivial
real connection and the original metric. The adjoint propagation theorem is
not specialized to a different fiber. Its scalar analogue below instead
uses the ordinary chain rule, the actual cover differential and the already
proved naturality of the SAME Levi-Civita connection.

No scalar derivative lift is assumed. A lift of the input scalar is iterated
by its actual derivative and the actual covering Christoffel symbols.
Global multiplier bounds require a separate compact-cover and tail argument.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ScalarNormalCoverJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ContractRevision20261020
open NativeNormalCoverLeviCivita NativeNormalCoverPullbackFields
open NativeOrbifoldBaseDifferential NativeGlobalTangentValues NativeCovariantCalculus
open NativeModelTensorCoefficients NativeModelCovariantTensor NativeModelCovariantAlgebra
open ScalarNativeJets

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualScalarCoverCovariantTensor {p : ℕ} (s : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ℝ) :=
  actualModelCovariantTensor (actualAtlasCoverSmoothMetric S hS s)
    (fun _ => 0) f

theorem actualScalarCoverCovariantTensor_contDiffOn {p : ℕ}
    (s : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ℝ)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)) :
    ContDiffOn ℝ ∞ (actualScalarCoverCovariantTensor S hS s f)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
  actualModelCovariantTensor_contDiffOn (actualAtlasCoverSmoothMetric S hS s)
    (fun _ => 0) f _ (S.atlas.charts s).uniformizing_open contDiffOn_const hf

/-- The genuine scalar differential on the base, evaluated at the literal
cover tangent, is the derivative of its pullback. -/
theorem actualScalarCover_differential
    (s : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ (f : ASDGeometry.Complement S.completion → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f →
      ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Model 4),
      scalarConnection f (coverPoint nu (S.atlas.charts s).chart z)
        (coverTangent nu (S.atlas.charts s).chart z v) =
        fderiv ℝ (f ∘ coverBaseExtension S.bundle (S.atlas.charts s) q₀) z.val v := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro f hf z v
  let base := coverBaseExtension S.bundle (S.atlas.charts s) q₀
  have hbase := (coverBaseExtension_contMDiffAt S.bundle
    (S.atlas.charts s) q₀ z).mdifferentiableAt (by simp)
  have hv := mvfderiv_comp_apply z.val
    ((hf (base z.val)).mdifferentiableAt (by simp)) hbase
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
  rw [mvfderiv_eq_fderiv] at hv
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] at hv
  dsimp only [base] at hv
  rw [coverBaseExtension_mfderiv_apply S.bundle (S.atlas.charts s) q₀ z v,
    coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ z] at hv
  exact hv.symm

include hS in
/-- One common physical tensor and one common family of physical fields
are used on both sides; no independent contraction witnesses are chosen. -/
theorem actualScalarCover_covariant_contraction {p : ℕ}
    (s : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ℝ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ (T : Tensor (n := 4)
      (V := Bundle.Trivial (ASDGeometry.Complement S.completion) ℝ) p),
      (∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), f z.val v =
        T (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) →
      SmoothTensor ℝ T →
      ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Model 4) (X : Fin p → ASDConfiguration.VectorField (G := S.completion)),
      (∀ j, ASDConfiguration.SmoothVectorField (X j)) →
      scalarConnection (fun q => T q (fun j => X j q))
        (coverPoint nu (S.atlas.charts s).chart z)
        (coverTangent nu (S.atlas.charts s).chart z v) =
      fderiv ℝ (fun y => f y (fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4)
        (coverBaseExtension S.bundle (S.atlas.charts s) q₀) (X j) y)) z.val v := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro T heq hT z v X hX
  let base := coverBaseExtension S.bundle (S.atlas.charts s) q₀
  let u := fun q => T q (fun j => X j q)
  have hu : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ u :=
    (contMDiff_trivial_section_iff (𝓡 4) ℝ u).mp
      (smoothTensor_contraction_contMDiff ℝ T hT X hX)
  have he : u ∘ base =ᶠ[𝓝 z.val]
      (fun y => f y (fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4)
        base (X j) y)) := by
    filter_upwards [(S.atlas.charts s).offAxis_open.mem_nhds z.property] with y hy
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨y,hy⟩
    have hpoint : base y = coverPoint nu (S.atlas.charts s).chart zz :=
      coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ zz
    calc
      u (base y) = u (coverPoint nu (S.atlas.charts s).chart zz) := congrArg u hpoint
      _ = f y (fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4)
          base (X j) y) := by
        rw [heq zz]
        dsimp only [u]
        apply congrArg (T (coverPoint nu (S.atlas.charts s).chart zz))
        funext j
        exact (actualAtlasCover_mpullback_apply S hS s q₀ zz (X j)).symm
  rw [actualScalarCover_differential S s q₀ u hu z v,he.fderiv_eq]

/-- The next full-cover scalar tensor agrees with the actual next native
tensor, including every Levi-Civita correction on the SAME tangent slots. -/
theorem actualScalarCoverCovariantTensor_eq {p : ℕ}
    (s : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ℝ)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ (T : Tensor (n := 4)
      (V := Bundle.Trivial (ASDGeometry.Complement S.completion) ℝ) p)
      (hT : SmoothTensor ℝ T),
      (∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), f z.val v =
        T (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) →
      ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin (p+1) → Model 4),
        actualScalarCoverCovariantTensor S hS s f z.val v =
        nativeCovariantTensor ℝ S.metricData.metric scalarConnection T hT
          (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro T hT heq z v
  let q := coverPoint nu (S.atlas.charts s).chart z
  let P : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ℝ :=
    (nativeCovariantTensor ℝ S.metricData.metric scalarConnection T hT q).compContinuousLinearMap
      (fun _ => coverTangent nu (S.atlas.charts s).chart z)
  have hmaps : actualScalarCoverCovariantTensor S hS s f z.val = P := by
    apply actualModelTensor_ext_basis
    intro index
    let e : Fin (p+1) → Model 4 :=
      fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)
    obtain ⟨X,hXs,hXvalue⟩ := exists_globalSmoothTangentValues q
      (fun j : Fin (p+1) => coverTangent nu (S.atlas.charts s).chart z (e j))
    let base := coverBaseExtension S.bundle (S.atlas.charts s) q₀
    let Y : Fin (p+1) → VectorField (n := 4) (M := Model 4) :=
      fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4) base (X j)
    have hy (j : Fin (p+1)) : Y j z.val = e j :=
      actualAtlasCover_mpullback_eq_of_value S hS s q₀ z (e j) (X j) (hXvalue j)
    have hY (j : Fin (p+1)) : DifferentiableAt ℝ (Y j) z.val :=
      (actualAtlasCover_mpullback_contDiffAt S hS s q₀ z (X j)
        (hXs j q)).differentiableAt (by simp)
    have hfz : DifferentiableAt ℝ f z.val :=
      (hf.contDiffAt
        ((S.atlas.charts s).uniformizing_open.mem_nhds z.property.1)).differentiableAt (by simp)
    have hmodel := actualModelCovariantTensor_basis_moving_fields
      (actualAtlasCoverSmoothMetric S hS s) (fun _ => 0) f z.val index Y hy hfz hY
    rw [hy 0] at hmodel
    have hdirection := actualScalarCover_covariant_contraction S hS s q₀ f T heq hT
      z (e 0) (fun j : Fin p => X j.succ) (fun j => hXs j.succ)
    change scalarConnection (fun q => T q (fun j : Fin p => X j.succ q)) q
        (coverTangent nu (S.atlas.charts s).chart z (e 0)) =
      fderiv ℝ (fun y => f y (fun j : Fin p => Y j.succ y)) z.val (e 0) at hdirection
    have hcorr (slot : Fin p) :
        f z.val (Function.update (fun j : Fin p => Y j.succ z.val) slot
          (leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s)
            (Y slot.succ) (Y 0) z.val)) =
        T q (Function.update (fun j : Fin p => X j.succ q) slot
          (leviCivitaFormula S.metricData.metric (X slot.succ) (X 0) q)) := by
      rw [heq z]
      apply congrArg (T q)
      funext j
      by_cases hj : j = slot
      · subst j
        simp only [Function.update_self]
        exact actualAtlasCover_mpullback_leviCivita S hS s q₀ z (X 0)
          (X slot.succ) (hXs 0 q) (hXs slot.succ q)
      · simp only [Function.update_of_ne hj]
        exact actualAtlasCover_mpullback_apply S hS s q₀ z (X j.succ)
    have hn := nativeCovariantTensor_on_differentiable_fields ℝ S.metricData.metric
      scalarConnection T hT X q (fun j => (hXs j q).mdifferentiableAt (by simp))
    rw [nativeCovariantStep_eq_action] at hn
    change nativeCovariantTensor ℝ S.metricData.metric scalarConnection T hT q
        (fun j => X j q) =
      scalarConnection (fun q => T q (fun j => X j.succ q)) q (X 0 q) -
        ∑ slot : Fin p, T q (Function.update (fun j => X j.succ q) slot
          (leviCivitaFormula S.metricData.metric (X slot.succ) (X 0) q)) at hn
    have hargs : (fun j => X j q) =
        (fun j => coverTangent nu (S.atlas.charts s).chart z (e j)) := funext hXvalue
    rw [hargs,hXvalue 0] at hn
    change actualModelCovariantTensor (actualAtlasCoverSmoothMetric S hS s)
      (fun _ => 0) f z.val
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) =
      nativeCovariantTensor ℝ S.metricData.metric scalarConnection T hT q
        (fun j => coverTangent nu (S.atlas.charts s).chart z (e j))
    rw [hmodel,hn,hdirection]
    simp only [ContinuousLinearMap.zero_apply,add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro slot hs
    exact hcorr slot
  exact congrArg (fun A => A v) hmaps

/-- An explicit same-lift recursion on the full uniformizing open set.
Zero connection coefficients are justified by the actual trivial scalar
connection, not by a replacement of the original adjoint connection. -/
def actualScalarCoverJet (s : Completion.Surface d) (f : Model 4 → ℝ) :
    (j : ℕ) → Model 4 →
      ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank 0 j) => Model 4) ℝ :=
  Nat.rec
    (motive := fun j => Model 4 →
      ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank 0 j) => Model 4) ℝ)
    (fun z => actualModelTensorFromCoefficients (fun _ => f z))
    (fun _ previous => actualScalarCoverCovariantTensor S hS s previous)

theorem actualScalarCoverJet_zero (s : Completion.Surface d)
    (f : Model 4 → ℝ) (z : Model 4) (v : Fin 0 → Model 4) :
    actualScalarCoverJet S hS s f 0 z v = f z := by
  let index : Fin 0 → Fin 4 := fun i => Fin.elim0 i
  have hv : v = fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j) :=
    funext (fun j => Fin.elim0 j)
  rw [hv]
  exact actualModelTensorFromCoefficients_basis (fun _ => f z) index

theorem actualScalarCoverJet_contDiffOn (s : Completion.Surface d)
    (f : Model 4 → ℝ)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (j : ℕ) :
    ContDiffOn ℝ ∞ (actualScalarCoverJet S hS s f j)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  induction j with
  | zero =>
      exact actualModelTensorFromCoefficients_contDiffOn _ (fun z _ => f z)
        (fun _ => hf)
  | succ j ih =>
      exact actualScalarCoverCovariantTensor_contDiffOn S hS s _ ih

/-- Every derivative lift is computed from the single given scalar lift.
The conclusion identifies it with the native jet of the SAME scalar
function on the original complement, at the actual cover tangent vectors. -/
theorem actualScalarCoverJet_eq (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion) (f : Model 4 → ℝ)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
      (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi),
      (∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        f z.val = phi (coverPoint nu (S.atlas.charts s).chart z)) →
      ∀ (j : ℕ) (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin (tensorRank 0 j) → Model 4),
        actualScalarCoverJet S hS s f j z.val v =
        (scalarJet S.metricData.metric phi hphi j).val
          (coverPoint nu (S.atlas.charts s).chart z)
          (fun i => coverTangent nu (S.atlas.charts s).chart z (v i)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro phi hphi heq j
  induction j with
  | zero =>
      intro z v
      exact (actualScalarCoverJet_zero S hS s f z.val v).trans
        ((heq z).trans (scalarTensor_apply (n := 4) phi
          (coverPoint nu (S.atlas.charts s).chart z)
          (fun i : Fin 0 => coverTangent nu (S.atlas.charts s).chart z (v i))).symm)
  | succ j ih =>
      intro z v
      exact actualScalarCoverCovariantTensor_eq S hS s q₀
        (actualScalarCoverJet S hS s f j)
        (actualScalarCoverJet_contDiffOn S hS s f hf j)
        (scalarJet S.metricData.metric phi hphi j).val
        (scalarJet S.metricData.metric phi hphi j).property ih z v

#print axioms actualScalarCoverCovariantTensor_contDiffOn
#print axioms actualScalarCover_differential
#print axioms actualScalarCover_covariant_contraction
#print axioms actualScalarCoverCovariantTensor_eq
#print axioms actualScalarCoverJet_zero
#print axioms actualScalarCoverJet_contDiffOn
#print axioms actualScalarCoverJet_eq

end KnotHolonomy.ContractRevision20261021.ScalarNormalCoverJets

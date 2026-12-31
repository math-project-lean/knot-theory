import KnotHolonomy.FullContracts20261013.BoundaryModelRetained
import KnotHolonomy.Dots.Development.FlatCorrespondence.AbelianNormalizedRealization
import KnotHolonomy.FullContracts20261013.FloerConstruction
import KnotHolonomy.Family.KnotComplementPathConnected
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementGaugeClassification

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000

open KnotHolonomy.Family.KnotComplementPathConnected
open Filter
set_option maxHeartbeats 18400000
set_option maxRecDepth 13800
set_option synthInstance.maxHeartbeats 940000

namespace KnotHolonomy.ProofExecution20261113.OriginalDiagonalFlatHolonomyGivesAGlobalUnitPhaseForTheOffDiagonalPower

local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

private def lowerEntry (U : SU2) : ℂ := (U : Matrix2) 1 1

private theorem lower_mul (U V : SU2) (hz : (V : Matrix2) 0 1 = 0) :
    lowerEntry (U * V) = lowerEntry U * lowerEntry V := by
  change ((U : Matrix2) * (V : Matrix2)) 1 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, hz, lowerEntry]

private theorem lower_pow (U : SU2) (hz : (U : Matrix2) 0 1 = 0) (n : ℕ) :
    lowerEntry (U ^ n) = lowerEntry U ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change (1 : Matrix2) 1 1 = 1
    exact Matrix.one_apply_eq _
  | succ n ih => rw [pow_succ, pow_succ, lower_mul _ _ hz, ih]

private theorem transport_diagonal (K : Representative) (A : FlatConnection K)
    (hdiag : ∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
        ∃ a : ℝ, A.val.val p v = a • BoundaryModel.generator)
    {x y : Complement K} (γ : Path.Homotopic.Quotient x y) :
    let T := complementFlatTransport K A.val.val A.val.property.1 A.val.property.2 A.property γ
    (T : Matrix2) 0 1 = 0 ∧ (T : Matrix2) 1 0 = 0 := by
  intro T
  have hc (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      (birthSignGauge : Matrix2) * A.val.val p v = A.val.val p v * (birthSignGauge : Matrix2) := by
    obtain ⟨a,ha⟩ := hdiag p v
    rw [birthSignGauge_coe, ha, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have he : T = birthSignGauge * T * birthSignGauge⁻¹ :=
    complementFlatTransport_gauge K A.val.val A.val.property.1 A.val.property.2 A.property
      A.val.val A.val.property.1 A.val.property.2 A.property (fun _ => birthSignGauge)
      mdifferentiable_const (constantGaugeTransform_eq_of_commute A.val.val birthSignGauge hc) γ
  have hcomm : T * birthSignGauge = birthSignGauge * T := eq_mul_inv_iff_mul_eq.mp he
  apply matrix_commute_H_offDiagonal
  rw [← birthSignGauge_coe]
  exact congrArg (fun U : SU2 => (U : Matrix2)) hcomm

private def entry : Matrix2 →L[ℝ] ℂ :=
  ({ toFun := fun Z => Z 1 1
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix2 →ₗ[ℝ] ℂ).toContinuousLinearMap

private theorem power_derivative {K : Representative} {x : Complement K}
    (g : Complement K → ℂ) (hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g x)
    (u : TangentSpace (𝓡 3) x) (a : ℂ)
    (h : mvfderiv (𝓡 3) g x u = a * g x) (n : ℕ) (hn : 0 < n) :
    mvfderiv (𝓡 3) (fun y => g y ^ n) x u = (n : ℂ) * a * g x ^ n := by
  have hpow : Differentiable ℝ (fun w : ℂ => w ^ n) := by fun_prop
  change mvfderiv (𝓡 3) ((fun w : ℂ => w ^ n) ∘ g) x u = _
  rw [mvfderiv_comp x (hpow (g x)).mdifferentiableAt (hg.mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv, fderiv_pow_ring]
  change ((n • g x ^ (n - 1)) : ℂ) * mvfderiv (𝓡 3) g x u = _
  rw [nsmul_eq_mul, h]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, pow_succ]
  ring

theorem the_actual_diagonal_connection_with_finite_holonomy_has_a_global_smooth_unit_phase_with_twice_the_positive_longitudinal_derivative :
  ∀ (K : Representative) (ν : ℕ) (A : FlatConnection K) (b : Complement K),
    0 < ν → (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
        ∃ a : ℝ, A.val.val p v = a • BoundaryModel.generator) →
    (∀ γ : FundamentalGroup (Complement K) b, holonomy A b γ ^ ν = 1) →
    ∃ h : Complement K → ℂ,
        ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h ∧ (∀ p, ‖h p‖ = 1) ∧
        ∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
          mvfderiv (𝓡 3) h p v =
            2 * (ν : ℂ) * A.val.val p v 0 0 * h p := by
  intro K ν A b hν hdiag hhol
  let T : {x y : Complement K} → Path.Homotopic.Quotient x y → SU2 :=
    fun γ => complementFlatTransport K A.val.val A.val.property.1 A.val.property.2 A.property γ
  let h := fun x => lowerEntry (T (actualComplementReferencePaths K b x)) ^ (2 * ν)
  have hind (x : Complement K) (η : Path.Homotopic.Quotient b x) :
      h x = lowerEntry (T η) ^ (2 * ν) := by
    let γ := actualComplementReferencePaths K b x
    let W := T (γ.trans η.symm)
    have hW : W = (T η)⁻¹ * T γ := by
      unfold W T complementFlatTransport
      rw [parallelFrameTransport_trans, parallelFrameTransport_symm]
    have hγ : T γ = T η * W := by rw [hW, mul_inv_cancel_left]
    have hw : W ^ ν = 1 := hhol (γ.trans η.symm)
    have hz : (W : Matrix2) 0 1 = 0 := (transport_diagonal K A hdiag (γ.trans η.symm)).1
    have hp : lowerEntry W ^ ν = 1 := by
      rw [← lower_pow W hz, hw]
      change (1 : Matrix2) 1 1 = 1
      exact Matrix.one_apply_eq _
    have hp' : lowerEntry W ^ (2 * ν) = 1 := by
      rw [Nat.mul_comm, pow_mul, hp, one_pow]
    change lowerEntry (T γ) ^ (2 * ν) = _
    rw [hγ, lower_mul _ _ hz, mul_pow, hp', mul_one]
  have hnorm (x : Complement K) : ‖h x‖ = 1 := by
    let γ := actualComplementReferencePaths K b x
    obtain ⟨h01,h10⟩ := transport_diagonal K A hdiag γ
    obtain ⟨hn,hi⟩ := su2_diagonal_entries (T γ) h01 h10
    change ‖((T γ : Matrix2) 1 1) ^ (2 * ν)‖ = 1
    rw [norm_pow, hi, norm_inv, hn, inv_one, one_pow]
  have hpoint (x : Complement K) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ h x ∧
      ∀ u : TangentSpace (𝓡 3) x,
        mvfderiv (𝓡 3) h x u = 2 * (ν : ℂ) * A.val.val x u 0 0 * h x := by
    let i := (complementSimplyConnectedOpenCover K).indexAt x
    have hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i :=
      (complementSimplyConnectedOpenCover K).mem_baseSet_at x
    let F := fun y => (complementTransportedFrame K A.val.val A.val.property.1
      A.val.property.2 A.property b i y : Matrix2)
    have hF : ContMDiffAt (𝓡 3) 𝓘(ℝ, Matrix2) ∞ F x :=
      complementTransportedFrame_contMDiffAt K A.val.val A.val.property.1 A.val.property.2
        A.property b i x hx
    let g := entry ∘ F
    have hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g x :=
      (entry.contDiff.contMDiff : ContMDiff 𝓘(ℝ, Matrix2) 𝓘(ℝ, ℂ) ∞ entry).contMDiffAt.comp x hF
    have heq : h = fun y => g y ^ (2 * ν) := by
      funext y
      exact hind y (localFrameAt (actualComplementReferencePaths K b)
        ((complementSimplyConnectedOpenCover K).simplyConnected i) y)
    rw [heq]
    have hpow : ContDiff ℝ ∞ (fun z : ℂ => z ^ (2 * ν)) := by fun_prop
    refine ⟨hpow.contMDiff.contMDiffAt.comp x hg, ?_⟩
    intro u
    have hdx : mvfderiv (𝓡 3) F x u = -(A.val.val x u * F x) :=
      complementTransportedFrame_mvfderiv K A.val.val A.val.property.1 A.val.property.2
        A.property b i x hx u
    have hdg : mvfderiv (𝓡 3) g x u = A.val.val x u 0 0 * g x := by
      unfold g
      rw [mvfderiv_comp x entry.differentiableAt.mdifferentiableAt (hF.mdifferentiableAt (by simp)),
        mvfderiv_eq_fderiv, entry.fderiv]
      change entry (mvfderiv (𝓡 3) F x u) = _
      rw [hdx]
      change (-(A.val.val x u * F x)) 1 1 = A.val.val x u 0 0 * F x 1 1
      obtain ⟨a,ha⟩ := hdiag x u
      rw [ha, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp [BoundaryModel.generator]
    have hd := power_derivative g hg u _ hdg (2 * ν) (by positivity)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hd
    exact hd
  exact ⟨h, fun x => (hpoint x).1, hnorm, fun x => (hpoint x).2⟩

end KnotHolonomy.ProofExecution20261113.OriginalDiagonalFlatHolonomyGivesAGlobalUnitPhaseForTheOffDiagonalPower

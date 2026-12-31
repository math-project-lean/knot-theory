import Lean
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

noncomputable section

open Set Filter Function Bundle Manifold unitInterval
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame
open KnotHolonomy.ProofExecution20261113.B2853ActualLoopImageCutoffs
open KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
open scoped _root_.Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

open private restrictedFrame complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private originalWholeLoopImage_isCompact originalWholeLoopImage_inside_frame from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
open private smooth_add smooth_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private correctedSmoothSU2 from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature

set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

abbrev PhysicalPoint (S : ASDSetup.Raw.{u} disk ν omega) := ASDGeometry.Complement S.completion

def ActualSmoothPhysicalDirection (S : ASDSetup.Raw.{u} disk ν omega)
    (b : ASDAdjoint.CovariantTensor S.bundle 1) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b

/-- One fixed actual frame and pair of scalar cutoffs, for the entire literal
native family. The family of genuine SU(2) connections is constructed. -/
structure NativeAffineAtomCharts (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (a b : ASDAdjoint.CovariantTensor S.bundle 1) where
  A : ℝ → ASDConfiguration.SmoothSU2Connection S.bundle
  native : ∀ t : ℝ, (A t).val.val = CobordismPerturbations.nativeAffineFamily S a b t
  χ : PhysicalPoint S → ℝ
  ψ : PhysicalPoint S → ℝ
  χSupport : tsupport χ ⊆ complementFrameDomain S.bundle X.frameChart
  C : ∀ t, ActualAtomTransportChart S X (A t)
  frame : ∀ t, (C t).frame = X.frameChart
  columns : ∀ t, (C t).χ = χ
  plateau : ∀ t, (C t).ψ = ψ

theorem the_actual_affine_interior_atom_has_one_simultaneous_native_chart
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (ha : ActualSmoothPhysicalDirection S a) (hb : ActualSmoothPhysicalDirection S b) :
    Nonempty (NativeAffineAtomCharts S X a b) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hAffine (t : ℝ) :
      ∃ A : ASDConfiguration.SmoothSU2Connection S.bundle,
        A.val.val = CobordismPerturbations.nativeAffineFamily S a b t := by
    exact correctedSmoothSU2 S.bundle S.adjoint S.reference (a + t • b)
      (smooth_add S.bundle S.adjoint a (t • b) ha (smooth_smul S.bundle S.adjoint b hb t))
  choose A hA using hAffine
  let U := complementFrameDomain S.bundle X.frameChart
  let L := originalWholeLoopImage S X
  obtain ⟨χ,ψ,_,_,hχ,hψ,hχU,hψU,hOne⟩ :=
    the_whole_actual_compact_loop_image_has_two_nested_smooth_cutoffs S.completion L U
      (originalWholeLoopImage_isCompact S X) (complementFrameDomain_open S.bundle _)
      (originalWholeLoopImage_inside_frame S X)
  have hCols := original_normalized_cut_column_smooth S.bundle X.frameChart χ hχ hχU
  have hPlateau (q : PhysicalPoint S) (hq : q ∈ L) :
      q ∈ U ∧ χ =ᶠ[𝓝 q] (fun _ => 1) ∧ ψ q = 1 := by
    have hψq := hOne q hq
    have hSup : q ∈ tsupport ψ := subset_closure (by simp [Function.mem_support,hψq])
    have hLocated := hψU hSup
    refine ⟨hLocated.1,?_,hψq⟩
    filter_upwards [isOpen_interior.mem_nhds hLocated.2] with p hp
    exact (interior_subset hp : p ∈ {y : PhysicalPoint S | χ y = 1})
  let C (t : ℝ) : ActualAtomTransportChart S X (A t) :=
    let hExt := the_actual_native_su2_curve_coefficient_has_a_smooth_cutoff_extension
        S.bundle X.frameChart χ ψ (A t) hCols hψ hψU
    ⟨X.frameChart,χ,ψ,hCols,hExt.1,hExt.2.1,X.actualOutput_in_normalizing_chart,hPlateau⟩
  exact ⟨⟨A,hA,χ,ψ,hχU,C,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩

/-- The tangent inserted in the original loop is the actual physical variation
read on the same normalized cut columns, not a derivative oracle. -/
def nativeInsertedMatrix (S : ASDSetup.Raw.{u} disk ν omega)
    (frame : PhysicalPoint S) (χ ψ : PhysicalPoint S → ℝ)
    (b : ASDAdjoint.CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts
    ∀ q : PhysicalPoint S, TangentSpace (𝓡 4) q → Matrix2 := by
  letI := S.completion.ambientCharts
  exact fun q v => ψ q • (fun i j =>
    (restrictedFrame S.bundle frame q
      (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (b q (fun _ => v))
        (cutColumn S.bundle frame χ j q))) i)

theorem the_native_cut_coefficient_is_affine_in_the_actual_inserted_direction
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b) :
    letI := S.completion.ambientCharts
    ∀ (t : ℝ) (q : PhysicalPoint S) (v : TangentSpace (𝓡 4) q),
      plateauMatrix S.bundle X.frameChart F.χ F.ψ (F.A t) q v =
        plateauMatrix S.bundle X.frameChart F.χ F.ψ (F.A 0) q v +
          t • nativeInsertedMatrix S X.frameChart F.χ F.ψ b q v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro t q v
  have h0 (s : ASDConfiguration.Section S.bundle) :
      (F.A 0).val.val s q v =
        S.reference.val.val s q v +
          ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (a q (fun _ => v)) (s q) := by
    rw [F.native, CobordismPerturbations.nativeAffineFamily, ASDAdjoint.addToConnection_apply]
    simp
  have ht (s : ASDConfiguration.Section S.bundle) :
      (F.A t).val.val s q v =
        (F.A 0).val.val s q v +
          t • ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (b q (fun _ => v)) (s q) := by
    rw [F.native t, CobordismPerturbations.nativeAffineFamily, ASDAdjoint.addToConnection_apply, h0]
    simp only [ContinuousMultilinearMap.add_apply, ContinuousMultilinearMap.smul_apply]
    let L := ASDAdjoint.AdjointFiber.realEndInclusion (S.bundle.Fiber q)
    change _ + L (a q (fun _ => v) + t • b q (fun _ => v)) (s q) =
      _ + L (a q (fun _ => v)) (s q) + t • L (b q (fun _ => v)) (s q)
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, add_assoc]
  change F.ψ q • cutColumnMatrix S.bundle X.frameChart F.χ (F.A t) q v =
    F.ψ q • cutColumnMatrix S.bundle X.frameChart F.χ (F.A 0) q v +
      t • nativeInsertedMatrix S X.frameChart F.χ F.ψ b q v
  let J : Matrix2 := fun i j => (restrictedFrame S.bundle X.frameChart q
    (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (b q (fun _ => v))
      (cutColumn S.bundle X.frameChart F.χ j q))) i
  have hcol : cutColumnMatrix S.bundle X.frameChart F.χ (F.A t) q v =
      cutColumnMatrix S.bundle X.frameChart F.χ (F.A 0) q v +
        t • J := by
    ext i j
    change
      (restrictedFrame S.bundle X.frameChart q
        ((F.A t).val.val (cutColumn S.bundle X.frameChart F.χ j) q v)) i = _
    rw [ht]
    let U := (restrictedFrame S.bundle X.frameChart q).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    change
      (U ((F.A 0).val.val (cutColumn S.bundle X.frameChart F.χ j) q v +
        t • ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (b q (fun _ => v))
          (cutColumn S.bundle X.frameChart F.χ j q))) i =
      (U ((F.A 0).val.val (cutColumn S.bundle X.frameChart F.χ j) q v)) i +
        t • (U (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (b q (fun _ => v))
          (cutColumn S.bundle X.frameChart F.χ j q))) i
    rw [map_add,map_smul] <;> rfl
  rw [hcol, smul_add, smul_comm (F.ψ q) t] <;> rfl

/-- EXACT path used by the original B2853 atom transport, on its original curve. -/
def nativeAffineLoopCoefficient (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b)
    (q : PhysicalPoint S) (i : Fin X.arity) (t : ℝ) : MatrixTimePath := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let c := extChartAt (𝓡 4) X.baseChart
  let C := F.C t
  exact curveCoefficientPath (𝓡 4)
    (plateauMatrix S.bundle C.frame C.χ C.ψ (F.A t)) C.connectionSmooth
    (fun s => X.Q i (c q,s)) (X.smoothSlices i (c q))

def nativeInsertedLoopCoefficient (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b)
    (q : PhysicalPoint S) (i : Fin X.arity) : MatrixTimePath :=
  nativeAffineLoopCoefficient S X a b F q i 1 - nativeAffineLoopCoefficient S X a b F q i 0

theorem the_same_native_loop_coefficient_has_its_inserted_affine_first_jet
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b)
    (q : PhysicalPoint S) (i : Fin X.arity) :
    letI := S.completion.ambientCharts
    let γ := fun s : ℝ => X.Q i (extChartAt (𝓡 4) X.baseChart q,s)
    let B := nativeAffineLoopCoefficient S X a b F q i
    let D := nativeInsertedLoopCoefficient S X a b F q i
    (∀ s : I, D s = nativeInsertedMatrix S X.frameChart F.χ F.ψ b
      (γ s) (realCurveTangent (𝓡 4) γ s)) ∧
    (∀ t : ℝ, B t = B 0 + t • D) ∧
    ∀ t : ℝ, HasDerivAt B D t := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  dsimp only
  let γ := fun s : ℝ => X.Q i (extChartAt (𝓡 4) X.baseChart q,s)
  let B := nativeAffineLoopCoefficient S X a b F q i
  let D := nativeInsertedLoopCoefficient S X a b F q i
  change (∀ s : I, D s = nativeInsertedMatrix S X.frameChart F.χ F.ψ b
      (γ s) (realCurveTangent (𝓡 4) γ s)) ∧
    (∀ t : ℝ, B t = B 0 + t • D) ∧ ∀ t : ℝ, HasDerivAt B D t
  have hRead (t : ℝ) (s : I) :
      B t s = plateauMatrix S.bundle X.frameChart F.χ F.ψ (F.A t)
        (γ s) (realCurveTangent (𝓡 4) γ s) := by
    simp only [B, nativeAffineLoopCoefficient, curveCoefficientPath_apply, F.frame, F.columns, F.plateau, γ]
  have hPoint (t : ℝ) (s : I) :
      B t s = B 0 s + t • nativeInsertedMatrix S X.frameChart F.χ F.ψ b
        (γ s) (realCurveTangent (𝓡 4) γ s) := by
    rw [hRead t, hRead 0]
    exact the_native_cut_coefficient_is_affine_in_the_actual_inserted_direction
      S X a b F t _ _
  have hD (s : I) : D s = nativeInsertedMatrix S X.frameChart F.χ F.ψ b
      (γ s) (realCurveTangent (𝓡 4) γ s) := by
    change B 1 s - B 0 s = _
    rw [hPoint 1, one_smul, add_sub_cancel_left]
  have hAf (t : ℝ) : B t = B 0 + t • D := by
    apply ContinuousMap.ext
    intro s
    change B t s = B 0 s + t • D s
    rw [hD]
    exact hPoint t s
  refine ⟨hD,hAf,?_⟩
  intro t
  have hEq : B = (fun r : ℝ => B 0 + r • D) := funext hAf
  rw [hEq]
  apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
  have hZero : (fun r : ℝ => (B 0 + (t+r) • D) - (B 0 + t • D) - r • D) =
      (fun _ : ℝ => (0 : MatrixTimePath)) := by
    funext r
    rw [add_smul]
    abel
  rw [hZero]
  exact Asymptotics.isLittleO_zero (E' := MatrixTimePath) (g' := fun r : ℝ => r) (l := 𝓝 (0 : ℝ))

end KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private actualFiberEndpoint_eq_of_coefficient_eq from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

namespace KnotHolonomy.ProofExecution20261113.B2863ActualAffineCompactEndpoint

private theorem residual_transport_under_fixed_value_equalities
    (Eₜ Eaff E₀ Z Zaff : Matrix2) (c c' : ℝ)
    (hE : Eaff = Eₜ) (hZ : Zaff = Z) (hc : c = c')
    (h : ‖Eaff - E₀ - Zaff‖ ≤ c) :
    ‖Eₜ - E₀ - Z‖ ≤ c' := by
  subst Eaff
  subst Zaff
  subst c'
  exact h

/-- Native signed holonomy of the same time path and its exact affine move.
All rewriting of the residual itself is on already evaluated matrices. -/
theorem signed_endpoint_of_the_actual_affine_time_path
    (K : ℝ → MatrixTimePath) (hK : ∀ (r : ℝ) (s : I), K r s ∈ su2)
    (B : MatrixTimePath) (t : ℝ) (hAff : K t = K 0 + t • B) :
    let eₜ : Matrix2 := nonflatMatrixHolonomy (K t) (hK t)
    let e₀ : Matrix2 := nonflatMatrixHolonomy (K 0) (hK 0)
    let D : MatrixTimePath →L[ℝ] Matrix2 := actualSignedEndpointDuhamel (K 0) (hK 0)
    ‖eₜ - e₀ - t • D B‖ ≤ (64 * ‖B‖ ^ (2 : ℕ)) * ‖t‖ ^ (2 : ℕ) := by
  intro eₜ e₀ D
  let B₀ : MatrixTimePath := K 0
  let J : MatrixTimePath := t • B
  let hB₀ : ∀ s : I, B₀ s ∈ su2 := hK 0
  have ha : B₀ + J = K t := hAff.symm
  have hStep : ∀ s : I, (B₀ + J) s ∈ su2 := fun s =>
    Eq.mpr (congrArg (fun P : MatrixTimePath => P s ∈ su2) ha) (hK t s)
  let Eau : Matrix2 := nonflatMatrixHolonomy (B₀ + J) hStep
  let Za : Matrix2 := D J
  let Z : Matrix2 := t • D B
  let c : ℝ := 64 * ‖J‖ ^ (2 : ℕ)
  let c' : ℝ := (64 * ‖B‖ ^ (2 : ℕ)) * ‖t‖ ^ (2 : ℕ)
  have hE : Eau = eₜ := actualFiberEndpoint_eq_of_coefficient_eq hStep (hK t) ha
  have hZ : Za = Z := D.map_smul t B
  have hc : c = c' := by
    change 64 * ‖t • B‖ ^ (2 : ℕ) = (64 * ‖B‖ ^ (2 : ℕ)) * ‖t‖ ^ (2 : ℕ)
    rw [norm_smul,mul_pow]
    ring
  have hActual : ‖Eau - e₀ - Za‖ ≤ c :=
    the_actual_native_unitary_endpoint_has_its_signed_quadratic_duhamel_remainder B₀ J hB₀ hStep
  exact residual_transport_under_fixed_value_equalities eₜ Eau e₀ Z Za c c' hE hZ hc hActual

end KnotHolonomy.ProofExecution20261113.B2863ActualAffineCompactEndpoint

namespace KnotHolonomy.ProofExecution20261113.B2863ActualAffineCompactEndpoint

section CompactAmbientTaylor

open Set
open scoped _root_.Topology ContDiff
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A uniform ambient real second-order bound on the full compact convex ball
containing the genuine unitary tuples. No equivariance off that set is used. -/
theorem actual_smooth_value_has_uniform_derivative_and_quadratic_error
    (Φ : E → G) (hΦ : ContDiff ℝ ∞ Φ) (R : ℝ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ Metric.closedBall (0:E) R, ‖fderiv ℝ Φ x‖ ≤ M) ∧
      ∀ x ∈ Metric.closedBall (0:E) R, ∀ y ∈ Metric.closedBall (0:E) R,
        ‖Φ y - Φ x - fderiv ℝ Φ x (y - x)‖ ≤ L * ‖y-x‖ ^ (2 : ℕ) := by
  let K := Metric.closedBall (0:E) R
  let D := fderiv ℝ Φ
  have hK : IsCompact K := isCompact_closedBall (0:E) R
  have hC : Convex ℝ K := convex_closedBall (0:E) R
  have hD : ContDiff ℝ ∞ D := hΦ.fderiv_right (by simp)
  obtain ⟨M,hM⟩ := hK.bddAbove_image hD.continuous.norm.continuousOn
  obtain ⟨L,hL⟩ := hK.bddAbove_image
    (hD.continuous_fderiv (by simp)).norm.continuousOn
  have hm (x : E) (hx : x ∈ K) : ‖D x‖ ≤ max M 0 :=
    (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hl (x : E) (hx : x ∈ K) : ‖fderiv ℝ D x‖ ≤ max L 0 :=
    (hL (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  refine ⟨max M 0, max L 0, le_max_right _ _, le_max_right _ _, hm, ?_⟩
  intro x hx y hy
  have hDiff (z : E) (hz : z ∈ K) : ‖D z - D x‖ ≤ max L 0 * ‖z - x‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w _ => (hD.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
      hl hC hx hz
  let S := K ∩ Metric.closedBall x ‖y - x‖
  have hS : Convex ℝ S := hC.inter (convex_closedBall x ‖y - x‖)
  have hxs : x ∈ S := ⟨hx,by simp only [Metric.mem_closedBall,dist_self,norm_nonneg]⟩
  have hys : y ∈ S := ⟨hy,by simp only [Metric.mem_closedBall,dist_eq_norm,le_rfl]⟩
  have hErr (z : E) (hz : z ∈ S) : ‖D z - D x‖ ≤ max L 0 * ‖y - x‖ := by
    apply (hDiff z hz.1).trans
    exact mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz.2)
      (le_max_right _ _)
  let ℓ : E →L[ℝ] G := D x
  let Q : E → G := fun z => Φ z - ℓ z
  have hQ (z : E) (hz : z ∈ S) : HasFDerivWithinAt Q (D z - ℓ) S z :=
    ((hΦ.differentiable (by simp) z).hasFDerivAt.sub ℓ.hasFDerivAt).hasFDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hQ hErr hS hxs hys
  have hsub : Φ y - Φ x - ℓ (y - x) = Q y - Q x := by
    change Φ y - Φ x - ℓ (y - x) = (Φ y - ℓ y) - (Φ x - ℓ x)
    rw [map_sub]
    abel
  change ‖Φ y - Φ x - ℓ (y - x)‖ ≤ _
  rw [hsub]
  simpa only [pow_two,mul_assoc] using h

/-- Substitute the true endpoint linear jet into the ambient estimate, using
the same endpoint tuple and its exact signed Duhamel direction. -/
theorem quadratic_jet_compose_in_ambient_model
    (Φ : E → G) (hΦ : ContDiff ℝ ∞ Φ) (R A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x y p : E) (t : ℝ), x ∈ Metric.closedBall (0:E) R →
        y ∈ Metric.closedBall (0:E) R → ‖t‖ ≤ 1 → ‖p‖ ≤ A →
        ‖y - x - t • p‖ ≤ B * ‖t‖ ^ (2 : ℕ) →
        ‖Φ y - Φ x - t • fderiv ℝ Φ x p‖ ≤ C * ‖t‖ ^ (2 : ℕ) := by
  obtain ⟨M,L,hM,hL,hm,hErr⟩ :=
    actual_smooth_value_has_uniform_derivative_and_quadratic_error Φ hΦ R
  refine ⟨L*(A+B)^2+M*B, by positivity, ?_⟩
  intro x y p t hx hy ht hp hrem
  let D := fderiv ℝ Φ x
  have hd : ‖y-x‖ ≤ (A+B)*‖t‖ := by
    have hsplit : y - x = (y - x - t • p) + t • p := (sub_add_cancel _ _).symm
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have h1 := mul_le_mul_of_nonneg_left hp (norm_nonneg t)
    have h2 : ‖t‖ ^ (2 : ℕ) ≤ ‖t‖ := by nlinarith only [mul_nonneg (norm_nonneg t) (sub_nonneg.2 ht)]
    have h3 := mul_le_mul_of_nonneg_left h2 hB
    nlinarith only [h1,h3,hrem]
  have hEq :
      Φ y - Φ x - t • D p = (Φ y - Φ x - D (y-x)) + D (y-x-t • p) := by
    have hmap : D (y-x-t • p) = D (y-x) - t • D p :=
      (D.map_sub (y-x) (t • p)).trans
        (congrArg (fun z : G => D (y-x) - z) (D.map_smul t p))
    rw [hmap]
    abel
  rw [hEq]
  have h1 := hErr x hx y hy
  have h2 := D.le_opNorm (y-x-t • p)
  have h3 : ‖D‖ * ‖y-x-t • p‖ ≤ (M*B)*‖t‖^2 := by
    calc
      _ ≤ M * (B * ‖t‖^2) := mul_le_mul (hm x hx) hrem (norm_nonneg _) hM
      _ = _ := by ring
  have h4 : L*‖y-x‖^2 ≤ L*(A+B)^2*‖t‖^2 := by
    calc
      _ ≤ L*((A+B)*‖t‖)^2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg hA hB) (norm_nonneg _))).2 hd) hL
      _ = _ := by ring
  exact (norm_add_le _ _).trans ((add_le_add (h1.trans h4) (h2.trans h3)).trans_eq (by ring))

end CompactAmbientTaylor

section StrongPhysicalRead

open Set Filter MeasureTheory Asymptotics
open scoped _root_.Topology ENNReal

/-- A true pointwise quadratic estimate against one fixed physical L² profile
provides the strong derivative. The derivative's measurability is deduced
from actual difference quotients, not an extra premise. -/
theorem strong_physical_jet_of_fixed_quadratic_majorant
    {P E G : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    (μ : Measure P) (f : ℝ → P → E) (d : P → E) (g : P → G)
    (hf : ∀ t, MemLp (f t) 2 μ) (hg : MemLp g 2 μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hr : ∀ (t : ℝ), ‖t‖ ≤ 1 → ∀ q, ‖f t q - f 0 q - t • d q‖ ≤
      (B * ‖t‖ ^ 2) * ‖g q‖) :
    ∃ hd : MemLp d 2 μ,
      (∀ (t : ℝ), ‖t‖ ≤ 1 →
        ‖(hf t).toLp (f t) - (hf 0).toLp (f 0) - t • hd.toLp d‖ ≤
          (B * ‖t‖ ^ 2) * ‖hg.toLp g‖) ∧
      HasDerivAt (fun t => (hf t).toLp (f t)) (hd.toLp d) 0 := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ ≤ 1 := by
    have h := Metric.closedBall_mem_nhds (x := (0 : ℝ)) (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h] with x hx
    simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  have hO : (fun t : ℝ => ‖t‖ ^ (2 : ℕ)) =o[𝓝 0] (fun t => t) :=
    Asymptotics.isLittleO_norm_pow_id (by decide : (1 : ℕ) < 2)
  have hNative (q : P) : HasDerivAt (fun t => f t q) (d q) 0 := by
    apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
    have h : (fun t : ℝ => f t q - f 0 q - t • d q) =O[𝓝 0]
        (fun t : ℝ => ‖t‖ ^ (2 : ℕ)) := by
      apply IsBigO.of_bound (B * ‖g q‖)
      filter_upwards [hn] with t ht
      calc
        ‖f t q - f 0 q - t • d q‖ ≤ (B * ‖t‖ ^ 2) * ‖g q‖ := hr t ht q
        _ = (B * ‖g q‖) * ‖(‖t‖ ^ (2 : ℕ))‖ := by
          rw [Real.norm_of_nonneg (sq_nonneg (‖t‖ : ℝ))]
          ring
    simpa only [zero_add] using h.trans_isLittleO hO
  have hdM : AEStronglyMeasurable d μ := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
      (f := fun t q => t⁻¹ • (f t q - f 0 q))
    · intro t
      exact (((hf t).sub (hf 0)).const_smul t⁻¹).aestronglyMeasurable
    · exact ae_of_all μ fun q => by
        simpa only [zero_add] using (hNative q).tendsto_slope_zero
  have hG : MemLp (B • (fun q => ‖g q‖)) 2 μ :=
    (hg.norm.const_smul B)
  have hmaj : MemLp (fun q => ‖f 1 q - f 0 q‖ + B * ‖g q‖) 2 μ := by
    have hfg := (((hf 1).sub (hf 0)).norm).add hG
    change MemLp ((fun q => ‖(f 1 - f 0) q‖) + B • (fun q => ‖g q‖)) 2 μ
    exact hfg
  have hd : MemLp d 2 μ := by
    apply hmaj.mono' hdM
    exact ae_of_all μ fun q => by
      have hr1 := hr 1 (by simp) q
      have hsplit :
          d q = (f 1 q - f 0 q) - (f 1 q - f 0 q - d q) := by abel
      calc
        ‖d q‖ = ‖(f 1 q - f 0 q) - (f 1 q - f 0 q - d q)‖ :=
          congrArg norm hsplit
        _ ≤ ‖f 1 q - f 0 q‖ + ‖f 1 q - f 0 q - d q‖ := norm_sub_le _ _
        _ ≤ ‖f 1 q - f 0 q‖ + B * ‖g q‖ := add_le_add le_rfl (by simpa using hr1)
  have hBound (t : ℝ) (ht : ‖t‖ ≤ 1) :
      ‖(hf t).toLp (f t) - (hf 0).toLp (f 0) - t • hd.toLp d‖ ≤
        (B * ‖t‖ ^ 2) * ‖hg.toLp g‖ := by
    let F := (hf t).toLp (f t)
    let Z := (hf 0).toLp (f 0)
    let D := hd.toLp d
    let M := hg.toLp g
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (F-Z) (t • D), Lp.coeFn_sub F Z, Lp.coeFn_smul t D,
      (hf t).coeFn_toLp, (hf 0).coeFn_toLp, hd.coeFn_toLp, hg.coeFn_toLp]
        with q h1 h2 h3 h4 h5 h6 h7
    have hSub1 : (F - Z - t • D) q = (F - Z) q - (t • D) q := h1
    have hSub2 : (F - Z) q = F q - Z q := h2
    have hSmul : (t • D) q = t • D q := h3
    have hF : F q = f t q := h4
    have hZ : Z q = f 0 q := h5
    have hD : D q = d q := h6
    have hM : M q = g q := h7
    change ‖(F - Z - t • D) q‖ ≤ (B * ‖t‖ ^ 2) * ‖M q‖
    rw [hSub1,hSub2,hSmul,hF,hZ,hD,hM]
    exact hr t ht q
  refine ⟨hd,hBound,?_⟩
  apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
  have h : (fun t : ℝ => (hf t).toLp (f t) - (hf 0).toLp (f 0) - t • hd.toLp d) =O[𝓝 0]
      (fun t : ℝ => ‖t‖ ^ (2 : ℕ)) := by
    apply IsBigO.of_bound (B * ‖hg.toLp g‖)
    filter_upwards [hn] with t ht
    calc
      ‖(hf t).toLp (f t) - (hf 0).toLp (f 0) - t • hd.toLp d‖ ≤
          (B * ‖t‖ ^ 2) * ‖hg.toLp g‖ := hBound t ht
      _ = (B * ‖hg.toLp g‖) * ‖(‖t‖ ^ (2 : ℕ))‖ := by
        rw [Real.norm_of_nonneg (sq_nonneg (‖t‖ : ℝ))]
        ring
  simpa only [zero_add] using h.trans_isLittleO hO
end StrongPhysicalRead

end KnotHolonomy.ProofExecution20261113.B2863ActualAffineCompactEndpoint

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

section OriginalEndpointJet
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
open KnotHolonomy.ProofExecution20261113.B2853NativeMovingLoops
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative

theorem nativeAffineLoopCoefficient_is_su2
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b)
    (q : PhysicalPoint S) (i : Fin X.arity) (t : ℝ) :
    ∀ s : I, nativeAffineLoopCoefficient S X a b F q i t s ∈ su2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro s
  simp only [nativeAffineLoopCoefficient, curveCoefficientPath_apply]
  exact (F.C t).hLie _ _

/-- Same full-SU2 matrix read used by the B2853 native compact body atom. -/
def nativeAffineLoopHolonomy (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b)
    (q : PhysicalPoint S) (i : Fin X.arity) (t : ℝ) : SU2 :=
  nonflatMatrixHolonomy (nativeAffineLoopCoefficient S X a b F q i t)
    (nativeAffineLoopCoefficient_is_su2 S X a b F q i t)

def nativeAffineLoopDuhamel (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b)
    (q : PhysicalPoint S) (i : Fin X.arity) : Matrix2 :=
  actualSignedEndpointDuhamel (nativeAffineLoopCoefficient S X a b F q i 0)
    (nativeAffineLoopCoefficient_is_su2 S X a b F q i 0)
    (nativeInsertedLoopCoefficient S X a b F q i)

theorem the_same_closed_native_loop_has_its_signed_endpoint_quadratic_remainder
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b)
    (q : PhysicalPoint S) (i : Fin X.arity) (t : ℝ) :
    let H := nativeAffineLoopHolonomy S X a b F q i
    let γ := nativeAffineLoopDuhamel S X a b F q i
    let B := nativeInsertedLoopCoefficient S X a b F q i
    ‖(H t : Matrix2) - (H 0 : Matrix2) - t • γ‖ ≤
      (64 * ‖B‖ ^ (2 : ℕ)) * ‖t‖ ^ (2 : ℕ) := by
  let K : ℝ → MatrixTimePath := nativeAffineLoopCoefficient S X a b F q i
  let hK : ∀ (r : ℝ) (s : I), K r s ∈ su2 :=
    nativeAffineLoopCoefficient_is_su2 S X a b F q i
  let B : MatrixTimePath := nativeInsertedLoopCoefficient S X a b F q i
  have hAff : K t = K 0 + t • B :=
    (the_same_native_loop_coefficient_has_its_inserted_affine_first_jet S X a b F q i).2.1 t
  exact KnotHolonomy.ProofExecution20261113.B2863ActualAffineCompactEndpoint.signed_endpoint_of_the_actual_affine_time_path K hK B t hAff

theorem the_inserted_native_path_has_one_bound_on_the_whole_actual_body_support
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ tsupport X.ζ, ∀ i,
      ‖nativeInsertedLoopCoefficient S X a b F q i‖ ≤ M := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let c := extChartAt (𝓡 4) X.baseChart
  let K := tsupport X.ζ
  have hK : IsCompact K := X.compactζ.isCompact
  have hKP : K ⊆ c.source := fun q hq => (X.support_reads q hq).1
  have hKC : c '' K ⊆ X.parameterOpen := by
    rintro _ ⟨q,hq,rfl⟩
    exact (X.support_reads q hq).2
  have hc : ContinuousOn c c.source := continuousOn_extChartAt X.baseChart
  have hC : IsCompact (c '' K) := hK.image_of_continuousOn (hc.mono hKP)
  let B (t : ℝ) (i : Fin X.arity) (x : Model 4) : MatrixTimePath :=
    curveCoefficientPath (𝓡 4)
      (plateauMatrix S.bundle (F.C t).frame (F.C t).χ (F.C t).ψ (F.A t)) (F.C t).connectionSmooth
      (fun s => X.Q i (x,s)) (X.smoothSlices i x)
  have hB (t : ℝ) (i : Fin X.arity) : ContDiffOn ℝ ∞ (B t i) X.parameterOpen :=
    (the_same_original_four_dimensional_loops_have_smooth_actual_holonomy_parameters
      (G := S.completion) _ (F.C t).hLie (F.C t).connectionSmooth
      X.parameterOpen X.parameterTimeOpen (X.Q i) (X.smoothSlices i)
      X.parameter_isOpen X.time_isOpen X.time_covers_core (X.smoothQ i)).1
  have hbb (i : Fin X.arity) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ c '' K, ‖B 1 i x - B 0 i x‖ ≤ M := by
    obtain ⟨M,hM⟩ := hC.bddAbove_image
      ((((hB 1 i).sub (hB 0 i)).continuousOn.norm).mono hKC)
    exact ⟨max M 0,le_max_right _ _,fun x hx =>
      (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  choose M hM hD using hbb
  refine ⟨∑ i, M i, Finset.sum_nonneg (fun i _ => hM i), ?_⟩
  intro q hq i
  change ‖B 1 i (c q) - B 0 i (c q)‖ ≤ _
  exact (hD i _ (mem_image_of_mem _ hq)).trans (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i))

theorem the_same_actual_holonomy_tuple_has_uniform_signed_first_variation
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ tsupport X.ζ, ∀ t : ℝ,
      let h : ℝ → (Fin X.arity → Matrix2) :=
        fun r i => (nativeAffineLoopHolonomy S X a b F q i r : Matrix2)
      let D := fun i => nativeAffineLoopDuhamel S X a b F q i
      ‖h t‖ ≤ 1 ∧ ‖D‖ ≤ 8*M ∧
      ‖h t - h 0 - t • D‖ ≤ (64 * M ^ (2 : ℕ)) * ‖t‖ ^ (2 : ℕ) := by
  obtain ⟨M,hM,hB⟩ :=
    the_inserted_native_path_has_one_bound_on_the_whole_actual_body_support S X a b F
  refine ⟨M,hM,?_⟩
  intro q hq t h D
  let r : ℝ := (64 * M ^ (2 : ℕ)) * ‖t‖ ^ (2 : ℕ)
  let rem : Fin X.arity → Matrix2 := h t - h 0 - t • D
  have h₁ : 0 ≤ (1 : ℝ) := zero_le_one
  have h₂ : 0 ≤ (8 : ℝ) * M := mul_nonneg (by norm_num) hM
  have h₃ : 0 ≤ r := by
    change 0 ≤ (64 * M ^ (2 : ℕ)) * ‖t‖ ^ (2 : ℕ)
    positivity
  have hval : ‖h t‖ ≤ (1 : ℝ) := (pi_norm_le_iff_of_nonneg h₁).2
    (fun i => actual_su2_norm_le_one (nativeAffineLoopHolonomy S X a b F q i t))
  have hdir : ‖D‖ ≤ (8 : ℝ) * M := by
    apply (pi_norm_le_iff_of_nonneg h₂).2
    intro i
    change ‖nativeAffineLoopDuhamel S X a b F q i‖ ≤ (8 : ℝ) * M
    exact (actualSignedDuhamel_norm_apply_le
      (nativeAffineLoopCoefficient S X a b F q i 0)
      (nativeInsertedLoopCoefficient S X a b F q i)
      (nativeAffineLoopCoefficient_is_su2 S X a b F q i 0)).trans
      (mul_le_mul_of_nonneg_left (hB q hq i) (by norm_num))
  have hpt (i : Fin X.arity) : ‖rem i‖ ≤ r := by
    change ‖(nativeAffineLoopHolonomy S X a b F q i t : Matrix2) -
      (nativeAffineLoopHolonomy S X a b F q i 0 : Matrix2) -
      t • nativeAffineLoopDuhamel S X a b F q i‖ ≤ _
    have hm₂ := (sq_le_sq₀ (norm_nonneg (nativeInsertedLoopCoefficient S X a b F q i)) hM).2
      (hB q hq i)
    exact (the_same_closed_native_loop_has_its_signed_endpoint_quadratic_remainder
      S X a b F q i t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm₂ (by norm_num)) (sq_nonneg _))
  have hr : ‖rem‖ ≤ r := (pi_norm_le_iff_of_nonneg h₃).2 hpt
  exact ⟨hval,hdir,hr⟩
end OriginalEndpointJet


section GenuineCompactAdjointJet
/-- The same actual physical body's adjoint-coordinate value has a single
quadratic first-order remainder on the full compact support of its own cutoff. -/
theorem the_same_original_compact_body_atom_ambient_value_has_its_true_quadratic_jet
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ tsupport X.ζ, ∀ t : ℝ, ‖t‖ ≤ 1 →
      let h : ℝ → (Fin X.arity → Matrix2) :=
        fun r i => (nativeAffineLoopHolonomy S X a b F q i r : Matrix2)
      let δ : Fin X.arity → Matrix2 := fun i => nativeAffineLoopDuhamel S X a b F q i
      ‖X.Φambient (h t) - X.Φambient (h 0) - t • fderiv ℝ X.Φambient (h 0) δ‖ ≤
        C * ‖t‖ ^ (2 : ℕ) := by
  obtain ⟨M,hM,hJet⟩ :=
    the_same_actual_holonomy_tuple_has_uniform_signed_first_variation S X a b F
  obtain ⟨C,hC,hComp⟩ :=
    KnotHolonomy.ProofExecution20261113.B2863ActualAffineCompactEndpoint.quadratic_jet_compose_in_ambient_model X.Φambient X.smoothΦ 1 (8*M) (64*M^2)
      (by positivity) (by positivity)
  refine ⟨C,hC,?_⟩
  intro q hq t ht h δ
  have ht1 := hJet q hq t
  have ht0 := hJet q hq 0
  exact hComp (h 0) (h t) δ t
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using ht0.1)
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using ht1.1)
    ht ht1.2.1 ht1.2.2
end GenuineCompactAdjointJet


section PhysicalAffineAtom
open MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom
open private b2853ActualChartHolonomyAt from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
open private original_pointwise_zero_tensor_has_zero_old_read from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

abbrev AtomModel := ASDAdjoint.AdjointModel
abbrev NativeBodyL2 (S : ASDSetup.Raw.{u} disk ν omega) :=
  letI : MeasurableSpace (PhysicalPoint S) := borel _
  Lp ActualReadVector 2 S.measure

def physicalBodyAffineValue (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b) (t : ℝ) :
    ASDClosedGraph.TwoForm S.bundle :=
  localBodyAtom S X.ζ X.η (fun q => (normalizedActualAdjointFrame S.bundle X.frameChart q).symm
    (X.Φ (fun i => nativeAffineLoopHolonomy S X a b F q i t)))

def physicalBodyAffineDirection (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b) :
    ASDClosedGraph.TwoForm S.bundle :=
  localBodyAtom S X.ζ X.η (fun q => (normalizedActualAdjointFrame S.bundle X.frameChart q).symm
    (fderiv ℝ X.Φambient (fun i => (nativeAffineLoopHolonomy S X a b F q i 0 : Matrix2))
      (fun i => nativeAffineLoopDuhamel S X a b F q i)))

def physicalBodyUnitMajorant (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S) :
    ASDClosedGraph.TwoForm S.bundle :=
  localBodyAtom S X.ζ X.η (fun q =>
    (normalizedActualAdjointFrame S.bundle X.frameChart q).symm actualUnitAdjointModel)

/-- The fixed value used here is B2853's actual compact body atom in the exact
same frame and cut columns. It is not a value reconstructed from its norm. -/
theorem native_body_affine_value_is_B2853_actual_fixed_read
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b) (t : ℝ) :
    fixedPhysicalAtomRead S X (F.A t) (physicalBodyAffineValue S X a b F t) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := F.C t
  have hframe : C.frame = X.frameChart := F.frame t
  have hχ : C.χ = F.χ := F.columns t
  have hψ : C.ψ = F.ψ := F.plateau t
  have hh (q : PhysicalPoint S) (i : Fin X.arity) :
      nativeAffineLoopHolonomy S X a b F q i t = b2853ActualChartHolonomyAt S X (F.A t) C q i := rfl
  have hp : tsupport C.χ ⊆ complementFrameDomain S.bundle X.frameChart := by
    simpa only [hχ] using F.χSupport
  have hActual : physicalBodyAffineValue S X a b F t = actualAtomWithTransport S X (F.A t) C := by
    unfold physicalBodyAffineValue actualAtomWithTransport
    simp only [hframe,hh,b2853ActualChartHolonomyAt]
  rw [hActual]
  clear hActual hh hχ hψ
  revert hframe hp
  generalize C = C'
  rintro hframe hp
  rcases C' with ⟨frm,χ,ψ,hCols,hLie,hSmooth,hBase,hPlat⟩
  dsimp only at hframe hp
  subst frm
  exact ⟨χ,ψ,hLie,hSmooth,hCols,hp,fun q hq => (hPlat q hq).2.1,
    fun q hq => (hPlat q hq).2.2,rfl⟩

private def nativePhysicalAtomReadAt (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (q : PhysicalPoint S) : AtomModel →ₗ[ℝ] ActualReadVector := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let U := (normalizedActualAdjointFrame S.bundle X.frameChart q).symm.toLinearEquiv
  let L : AtomModel →ₗ[ℝ] ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber S.bundle q) :=
    { toFun := fun z => (X.ζ q • (X.η q).smulRight (U z)).toContinuousMultilinearMap
      map_add' := by
        intro x y
        apply ContinuousMultilinearMap.ext
        intro v
        change X.ζ q • (X.η q v • U (x + y)) =
          X.ζ q • (X.η q v • U x) + X.ζ q • (X.η q v • U y)
        rw [map_add, smul_add, smul_add]
      map_smul' := by
        intro t x
        apply ContinuousMultilinearMap.ext
        intro v
        change X.ζ q • (X.η q v • U (t • x)) = t • (X.ζ q • (X.η q v • U x))
        rw [map_smul]
        simp only [smul_smul]
        exact congrArg (fun r : ℝ => r • U x) (by ring) }
  exact (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 2)
    AtomModel S.metricData.metric q ASDDomains.coefficientBasis).comp L

private theorem nativePhysicalAtomReadAt_value
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (V : PhysicalPoint S → AtomModel) (q : PhysicalPoint S) :
    nativePhysicalAtomReadAt S X q (V q) =
      readOriginalFullCurvature S (localBodyAtom S X.ζ X.η
        (fun q => (normalizedActualAdjointFrame S.bundle X.frameChart q).symm (V q))) q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let T := localBodyAtom S X.ζ X.η
    (fun q => (normalizedActualAdjointFrame S.bundle X.frameChart q).symm (V q))
  change _ = readOriginalFullCurvature S T q
  exact (unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric
    (fun z => (T z).toContinuousMultilinearMap) q).symm

private theorem same_physical_body_affine_reads_have_fixed_native_majorant
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b) :
    letI : MeasurableSpace (PhysicalPoint S) := borel _
    (∀ t, MemLp (readOriginalFullCurvature S (physicalBodyAffineValue S X a b F t)) 2 S.measure) ∧
    MemLp (readOriginalFullCurvature S (physicalBodyUnitMajorant S X)) 2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (PhysicalPoint S) := borel _
  have hEach (t : ℝ) :
      MemLp (readOriginalFullCurvature S (physicalBodyAffineValue S X a b F t)) 2 S.measure ∧
      MemLp (readOriginalFullCurvature S (physicalBodyUnitMajorant S X)) 2 S.measure := by
    obtain ⟨χ,ψ,hLie,hSmooth,hCols,hSupp,hGerm,hψ,h⟩ :=
      the_same_actual_compact_interior_holonomy_atom_has_its_original_native_energy S hGeom hFrames X (F.A t)
    dsimp only at h
    obtain ⟨g, hmax, hOff, hStar, hMem, hMemOne, hBound⟩ := h
    let H q i := curveHolonomy (𝓡 4) (plateauMatrix S.bundle X.frameChart χ ψ (F.A t))
      hLie hSmooth (fun τ => X.Q i (extChartAt (𝓡 4) X.baseChart q,τ))
        (X.smoothSlices i (extChartAt (𝓡 4) X.baseChart q))
    let T := localBodyAtom S X.ζ X.η
      (fun q => (normalizedActualAdjointFrame S.bundle X.frameChart q).symm (X.Φ (H q)))
    have hFixed : fixedPhysicalAtomRead S X (F.A t) T :=
      ⟨χ,ψ,hLie,hSmooth,hCols,hSupp,hGerm,hψ,rfl⟩
    have hNewFixed := native_body_affine_value_is_B2853_actual_fixed_read S X a b F t
    have same :
        T = physicalBodyAffineValue S X a b F t :=
      (same_fixed_physical_atom_read_descends_from_every_actual_transport_chart
        S X (F.A t) T hFixed (F.C t)).trans
      (same_fixed_physical_atom_read_descends_from_every_actual_transport_chart
        S X (F.A t) _ hNewFixed (F.C t)).symm
    refine ⟨?_,hMemOne⟩
    rw [← same]
    exact hMem
  exact ⟨fun t => (hEach t).1,(hEach 0).2⟩

/-- One real uniform compact-body estimate against the original physical L²
unit-profile read, and an actual strong derivative on that very measure. -/
theorem the_same_native_compact_body_atom_has_its_actual_strong_affine_first_jet
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b) :
    letI : MeasurableSpace (PhysicalPoint S) := borel _
    let f := fun t => readOriginalFullCurvature S (physicalBodyAffineValue S X a b F t)
    let d := readOriginalFullCurvature S (physicalBodyAffineDirection S X a b F)
    let U := readOriginalFullCurvature S (physicalBodyUnitMajorant S X)
    ∃ (hf : ∀ t, MemLp (f t) 2 S.measure) (hd : MemLp d 2 S.measure)
      (hU : MemLp U 2 S.measure), ∃ C : ℝ, 0 ≤ C ∧
      (∀ t : ℝ, ‖t‖ ≤ 1 →
        (∀ q, ‖f t q - f 0 q - t • d q‖ ≤ C * ‖t‖^2 * ‖U q‖) ∧
        ‖(hf t).toLp (f t) - (hf 0).toLp (f 0) - t • hd.toLp d‖ ≤ C * ‖t‖^2 * ‖hU.toLp U‖) ∧
      HasDerivAt (fun t => (hf t).toLp (f t)) (hd.toLp d) 0 ∧
      ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (physicalBodyAffineDirection S X a b F) =
        physicalBodyAffineDirection S X a b F ∧
      (∀ q ∉ tsupport X.ζ, physicalBodyAffineDirection S X a b F q = 0) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (PhysicalPoint S) := borel _
  let f := fun t => readOriginalFullCurvature S (physicalBodyAffineValue S X a b F t)
  let d := readOriginalFullCurvature S (physicalBodyAffineDirection S X a b F)
  let U := readOriginalFullCurvature S (physicalBodyUnitMajorant S X)
  let B t q : Fin X.arity → Matrix2 := fun i =>
    (nativeAffineLoopHolonomy S X a b F q i t : Matrix2)
  let Y q : Fin X.arity → Matrix2 := fun i => nativeAffineLoopDuhamel S X a b F q i
  let adj q := (normalizedActualAdjointFrame S.bundle X.frameChart q).symm
  obtain ⟨hf,hU⟩ := same_physical_body_affine_reads_have_fixed_native_majorant
    S hGeom hFrames X a b F
  obtain ⟨C,hC,hComp⟩ :=
    the_same_original_compact_body_atom_ambient_value_has_its_true_quadratic_jet S X a b F
  have hR (t : ℝ) (ht : ‖t‖ ≤ 1) (q : PhysicalPoint S) :
      ‖f t q - f 0 q - t • d q‖ ≤ (C * ‖t‖ ^ 2) * ‖U q‖ := by
    let V (p : PhysicalPoint S) : AtomModel :=
      if p ∈ tsupport X.ζ then X.Φambient (B t p) - X.Φambient (B 0 p) -
        t • fderiv ℝ X.Φambient (B 0 p) (Y p) else 0
    have hV (p : PhysicalPoint S) : ‖adj p (V p)‖ ≤ C * ‖t‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map]
      by_cases hp : p ∈ tsupport X.ζ
      · have hVp : V p = X.Φambient (B t p) - X.Φambient (B 0 p) -
            t • fderiv ℝ X.Φambient (B 0 p) (Y p) := if_pos hp
        rw [hVp]
        exact hComp p hp t ht
      · have hVp : V p = 0 := if_neg hp
        rw [hVp,norm_zero]
        positivity
    have hCompare := actualInnerAtom_pointwise_majorized_by_same_scalar_form S X.ζ X.η
      (fun p => adj p (V p)) (fun p => adj p actualUnitAdjointModel) (C * ‖t‖ ^ 2)
      (by positivity) hV
      (fun p => (LinearIsometryEquiv.norm_map _ _).trans actualUnitAdjointModel_norm) q
    let L := nativePhysicalAtomReadAt S X q
    have hr : f t q - f 0 q - t • d q = L (V q) := by
      have hv (r : ℝ) : f r q = L (X.Φambient (B r q)) := by
        let hol (p : PhysicalPoint S) : Fin X.arity → SU2 :=
          fun i => nativeAffineLoopHolonomy S X a b F p i r
        have hϕ : X.Φambient (B r q) = X.Φ (hol q) := X.stableΦ (hol q)
        have hvq : L (X.Φ (hol q)) = f r q :=
          nativePhysicalAtomReadAt_value S X (fun p => X.Φ (hol p)) q
        exact hvq.symm.trans (congrArg L hϕ.symm)
      have hd : d q = L (fderiv ℝ X.Φambient (B 0 q) (Y q)) :=
        (nativePhysicalAtomReadAt_value S X (fun p => fderiv ℝ X.Φambient (B 0 p) (Y p)) q).symm
      let E₁ : AtomModel := X.Φambient (B t q)
      let E₀ : AtomModel := X.Φambient (B 0 q)
      let D₀ : AtomModel := fderiv ℝ X.Φambient (B 0 q) (Y q)
      have hL : L (E₁ - E₀ - t • D₀) = f t q - f 0 q - t • d q := by
        have hsub₁ := L.map_sub (E₁ - E₀) (t • D₀)
        have hsub₂ := L.map_sub E₁ E₀
        have hs := L.map_smul t D₀
        have hx₁ : L E₁ = f t q := (hv t).symm
        have hx₀ : L E₀ = f 0 q := (hv 0).symm
        have hdx : L D₀ = d q := hd.symm
        exact hsub₁.trans (by rw [hsub₂,hs,hx₁,hx₀,hdx])
      refine hL.symm.trans ?_
      by_cases hq : q ∈ tsupport X.ζ
      · have hvq : V q = E₁ - E₀ - t • D₀ := if_pos hq
        exact (congrArg L hvq).symm
      · have hζ : X.ζ q = 0 := Function.notMem_support.mp fun h => hq (subset_closure h)
        have hvq : V q = 0 := if_neg hq
        let w : AtomModel := E₁ - E₀ - t • D₀
        have hRead :
            L w = readOriginalFullCurvature S
              (localBodyAtom S X.ζ X.η (fun p => adj p w)) q :=
          nativePhysicalAtomReadAt_value S X (fun _ => w) q
        have hZero := original_pointwise_zero_tensor_has_zero_old_read S _ q
          (actualInChartAtom_zero S X.ζ X.η (fun p => adj p w) q hζ)
        exact (hRead.trans hZero).trans ((congrArg L hvq).trans L.map_zero).symm
    rw [hr]
    change ‖nativePhysicalAtomReadAt S X q (V q)‖ ≤ _
    rw [nativePhysicalAtomReadAt_value S X V q]
    exact hCompare
  obtain ⟨hd,hStrong,hDeriv⟩ :=
    KnotHolonomy.ProofExecution20261113.B2863ActualAffineCompactEndpoint.strong_physical_jet_of_fixed_quadratic_majorant S.measure f d U hf hU C hC hR
  refine ⟨hf,hd,hU,C,hC,fun t ht => ⟨hR t ht,hStrong t ht⟩,hDeriv,?_ ,?_⟩
  · exact actualInChartAtom_selfDual S _ _ _ X.selfDualη
  · intro q hq
    exact actualInChartAtom_zero S _ _ _ q
      (Function.notMem_support.mp fun h => hq (subset_closure h))
end PhysicalAffineAtom

end KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

section OriginalAffineGauge
open KnotHolonomy.Dots.Development.FlatCorrespondence
open private originalFiberSmooth restrictedFrame_inverse_smoothAt from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private coordinateBasis₂ matrixFromColumns matrixEntry₂ actual_normalized_frame_det
  original_normalized_forward_total_smoothOn basis₂_linear_read chart_columns_read_at_one
  normalized_frame_matrix_mulVec model_inner_basis_first matrixOfNativeEnd matrixOfNativeEnd_entry
  matrixOfNativeEnd_mul modelMatrixOfNormalizedAdjoint_injective from
  KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
open private constantCLM_mvfderiv complex_smul_section_at from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

/-- This is the literal adjoint relation on the two input deformation tensors.
It does not assume covariance of the body value or of any derivative. -/
def ActualNativeDirectionConjugates
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDConfiguration.SmoothGauge S.bundle)
    (b b' : ASDAdjoint.CovariantTensor S.bundle 1) : Prop :=
  letI := S.completion.ambientCharts
  ∀ (q : PhysicalPoint S) (v : TangentSpace (𝓡 4) q) (w : S.bundle.Fiber q),
    ASDAdjoint.AdjointFiber.toEnd _ (b' q (fun _ => v)) (g.map q w) =
      g.map q (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => v)) w)

theorem the_true_base_intertwiner_intertwines_the_entire_native_affine_family
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b a' b' : ASDAdjoint.CovariantTensor S.bundle 1)
    (F : NativeAffineAtomCharts S X a b) (F' : NativeAffineAtomCharts S X a' b')
    (g : ASDConfiguration.SmoothGauge S.bundle)
    (hg : ASDConfiguration.Intertwines S.bundle g (F.A 0) (F'.A 0))
    (hb : ActualNativeDirectionConjugates S g b b') :
    ∀ t : ℝ, ASDConfiguration.Intertwines S.bundle g (F.A t) (F'.A t) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro t secA hσ q v
  have hLine (Y : ASDAdjoint.CovariantTensor S.bundle 1) (Z : ASDAdjoint.CovariantTensor S.bundle 1)
      (A : NativeAffineAtomCharts S X Y Z) (r : ℝ)
      (s : ASDConfiguration.Section S.bundle) :
      (A.A r).val.val s q v = (A.A 0).val.val s q v +
        r • ASDAdjoint.AdjointFiber.toEnd _ (Z q (fun _ => v)) (s q) := by
    have h0 : (A.A 0).val.val s q v = S.reference.val.val s q v +
        ASDAdjoint.AdjointFiber.toEnd _ (Y q (fun _ => v)) (s q) := by
      rw [A.native 0,CobordismPerturbations.nativeAffineFamily,ASDAdjoint.addToConnection_apply]
      simp
    rw [A.native r,CobordismPerturbations.nativeAffineFamily,ASDAdjoint.addToConnection_apply,h0]
    simp only [ContinuousMultilinearMap.add_apply,ContinuousMultilinearMap.smul_apply]
    let L := ASDAdjoint.AdjointFiber.realEndInclusion (S.bundle.Fiber q)
    change _ + L (Y q (fun _ => v) + r • Z q (fun _ => v)) (s q) =
      _ + L (Y q (fun _ => v)) (s q) + r • L (Z q (fun _ => v)) (s q)
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,add_assoc]
  rw [hLine a' b' F', hLine a b F, hg secA hσ q v, hb q v (secA q)]
  let G := (g.map q).toContinuousLinearMap.restrictScalars ℝ
  change G ((F.A 0).val.val secA q v) +
    t • G (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => v)) (secA q)) =
      G ((F.A 0).val.val secA q v + t • ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => v)) (secA q))
  rw [map_add,map_smul]

private def actualGaugeFiberUnitary
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDConfiguration.SmoothGauge S.bundle)
    (q : PhysicalPoint S) : S.bundle.Fiber q ≃ₗᵢ[ℂ] S.bundle.Fiber q where
  toLinearEquiv := (g.map q).toLinearEquiv
  norm_map' w := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖g.map q w‖ ^ 2 = ‖w‖ ^ 2
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg Complex.re (g.hermitian q w w)

private def originalGaugeFrameUnitary
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDConfiguration.SmoothGauge S.bundle)
    (frame q : PhysicalPoint S) : SU2Model ≃ₗᵢ[ℂ] SU2Model :=
  (restrictedFrame S.bundle frame q).symm.trans
    ((actualGaugeFiberUnitary S g q).trans (restrictedFrame S.bundle frame q))

def originalGaugeInNormalizedBodyFrame
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDConfiguration.SmoothGauge S.bundle)
    (frame q : PhysicalPoint S) : Matrix2 :=
  fun i j => originalGaugeFrameUnitary S g frame q (coordinateBasis₂ j) i

private theorem originalGaugeInNormalizedBodyFrame_mem_SU2
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDConfiguration.SmoothGauge S.bundle)
    (frame q : PhysicalPoint S) :
    originalGaugeInNormalizedBodyFrame S g frame q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let T := originalGaugeFrameUnitary S g frame q
  let M := originalGaugeInNormalizedBodyFrame S g frame q
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    have h := T.inner_map_map (coordinateBasis₂ i) (coordinateBasis₂ j)
    change (Mᴴ * M) i j = (1 : Matrix2) i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, originalGaugeInNormalizedBodyFrame]
    change (∑ k : Fin 2, star ((T (coordinateBasis₂ i)) k) * (T (coordinateBasis₂ j)) k) = _
    calc
      _ = inner ℂ (T (coordinateBasis₂ i)) (T (coordinateBasis₂ j)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct,mul_comm]
      _ = inner ℂ (coordinateBasis₂ i) (coordinateBasis₂ j) := h
      _ = _ := by
        unfold coordinateBasis₂
        rw [model_inner_basis_first]
        simp [Matrix.one_apply,EuclideanSpace.basisFun_apply,eq_comm]
  · let u := T (coordinateBasis₂ 0)
    let w := T (coordinateBasis₂ 1)
    let B := restrictedFrame S.bundle frame q
    have he (z : SU2Model) : B.symm (T z) = g.map q (B.symm z) :=
      B.symm_apply_apply _
    have h := actual_normalized_frame_det S.bundle frame q u w
    change S.bundle.Determinant q (B.symm (T (coordinateBasis₂ 0)))
      (B.symm (T (coordinateBasis₂ 1))) = _ at h
    rw [he,he,g.determinant q,actual_normalized_frame_det S.bundle frame q] at h
    change M.det = 1
    rw [Matrix.det_fin_two]
    have hh : u 0 * w 1 - u 1 * w 0 = (1 : ℂ) := by
      simpa [coordinateBasis₂,EuclideanSpace.basisFun_apply,PiLp.single_apply] using h.symm
    change u 0 * w 1 - w 0 * u 1 = (1 : ℂ)
    rwa [mul_comm (w 0) (u 1)]

def originalGaugeInNormalizedBodyFrameGroup
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDConfiguration.SmoothGauge S.bundle)
    (frame q : PhysicalPoint S) : SU2 :=
  ⟨originalGaugeInNormalizedBodyFrame S g frame q,
    originalGaugeInNormalizedBodyFrame_mem_SU2 S g frame q⟩

private theorem actual_normalized_gauge_from_true_bundle_gauge_is_smooth_on_frame
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDConfiguration.SmoothGauge S.bundle)
    (frame : PhysicalPoint S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Matrix2) ∞ (originalGaugeInNormalizedBodyFrame S g frame)
      (complementFrameDomain S.bundle frame) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := originalFiberSmooth S.bundle
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hcols : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 2 → SU2Model) ∞
      (fun p j => originalGaugeFrameUnitary S g frame p (coordinateBasis₂ j)) q := by
    apply contMDiffAt_pi_space.mpr
    intro j
    have h1 := restrictedFrame_inverse_smoothAt S.bundle frame q hq
      (fun _ => coordinateBasis₂ j) contMDiffAt_const
    have h2 := g.smooth.contMDiffAt.comp q h1
    let z : TotalSpace SU2Model S.bundle.Fiber :=
      ⟨q,g.map q ((restrictedFrame S.bundle frame q).symm (coordinateBasis₂ j))⟩
    let W := (Bundle.TotalSpace.proj : TotalSpace SU2Model S.bundle.Fiber → PhysicalPoint S) ⁻¹'
      complementFrameDomain S.bundle frame
    have hW : IsOpen W := (complementFrameDomain_open S.bundle frame).preimage
      (FiberBundle.continuous_proj SU2Model S.bundle.Fiber)
    have hz : z ∈ W := hq
    have h3 := ((original_normalized_forward_total_smoothOn S.bundle frame) z hz).contMDiffAt
      (hW.mem_nhds hz)
    exact (h3.comp q h2).snd
  exact matrixFromColumns.contMDiff.contMDiffAt.comp q hcols
end OriginalAffineGauge


section OriginalClosedLoopGauge
open KnotHolonomy.Dots.Development.FlatCorrespondence
open private originalFiberSmooth from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private coordinateBasis₂ matrixEntry₂ chart_columns_read_at_one
  normalized_frame_matrix_mulVec basis₂_linear_read from
  KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
open private constantCLM_mvfderiv complex_smul_section_at from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

/-- Original relative gauge law in the SAME physical frame. The temporary
scalar bump extends only the coordinate coefficients of a test section. -/
theorem the_original_bundle_intertwiner_gives_the_actual_body_gauge_product_rule
    (S : ASDSetup.Raw.{u} disk ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (g : ASDConfiguration.SmoothGauge S.bundle) (hg : ASDConfiguration.Intertwines S.bundle g A B)
    (frame : PhysicalPoint S) (χa χb : PhysicalPoint S → ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (∀ j, ASDConfiguration.SmoothSection S.bundle (cutColumn S.bundle frame χa j)) →
    (∀ j, ASDConfiguration.SmoothSection S.bundle (cutColumn S.bundle frame χb j)) →
    ∀ (q : PhysicalPoint S), q ∈ complementFrameDomain S.bundle frame →
      χa =ᶠ[𝓝 q] (fun _ => 1) → χb =ᶠ[𝓝 q] (fun _ => 1) →
      ∀ v : TangentSpace (𝓡 4) q,
        let M := originalGaugeInNormalizedBodyFrame S g frame
        M q * cutColumnMatrix S.bundle frame χa A q v =
          cutColumnMatrix S.bundle frame χb B q v * M q + mvfderiv (𝓡 4) M q v := by
  classical
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := originalFiberSmooth E
  intro hColA hColB q hq hχa hχb v M
  let W := complementFrameDomain E frame
  have hW : IsOpen W := complementFrameDomain_open E frame
  obtain ⟨θ, -, hθW⟩ := (SmoothBumpFunction.nhds_basis_tsupport («I» := 𝓡 4) q).mem_iff.mp
    (hW.mem_nhds hq)
  ext i j
  let f (k : Fin 2) (y : PhysicalPoint S) : ℂ := θ y • M y k j
  let c := cutColumn E frame χb
  let secA := cutColumn E frame χa j
  let gσ : ASDConfiguration.Section E := fun p => g.map p (secA p)
  let T : ASDConfiguration.Section E := ∑ k : Fin 2, f k • c k
  have hgσ : ASDConfiguration.SmoothSection E gσ := by
    intro y
    exact g.smooth.contMDiffAt.comp y (hColA j).contMDiffAt
  have hMS := actual_normalized_gauge_from_true_bundle_gauge_is_smooth_on_frame S g frame
  have hf (k : Fin 2) : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (f k) := by
    intro y
    by_cases hy : y ∈ tsupport (θ : PhysicalPoint S → ℝ)
    · have hw := hθW hy
      have hm := (matrixEntry₂ k j).contMDiff.contMDiffAt.comp y
        ((hMS y hw).contMDiffAt (hW.mem_nhds hw))
      exact θ.contMDiffAt.smul hm
    · have h0 : ∀ᶠ z in 𝓝 y, θ z = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
        exact Function.notMem_support.mp fun hm => hz (subset_closure hm)
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [h0] with z hz
      simp [f,hz]
  have hterm (k : Fin 2) : ASDConfiguration.SmoothSection E (f k • c k) := by
    intro p
    exact complex_smul_section_at E (f k) (c k) p
      (hf k).contMDiffAt (hColB k).contMDiffAt
  have hsum : ASDConfiguration.SmoothSection E T := by
    rw [show T = f 0 • c 0 + f 1 • c 1 by simp [T,Fin.sum_univ_two]]
    exact (hterm 0).add_section (hterm 1)
  have hgerm : ∀ᶠ p in 𝓝 q, gσ p = T p := by
    filter_upwards [hχa,hχb,θ.eventuallyEq_one] with p ha hb hp
    apply (restrictedFrame E frame p).injective
    have hc (k : Fin 2) : restrictedFrame E frame p (c k p) = coordinateBasis₂ k := by
      rw [show c k p = (restrictedFrame E frame p).symm (coordinateBasis₂ k) from
        chart_columns_read_at_one E frame p χb hb k,LinearIsometryEquiv.apply_symm_apply]
    have hσ : secA p = (restrictedFrame E frame p).symm (coordinateBasis₂ j) :=
      chart_columns_read_at_one E frame p χa ha j
    have hcoeff (k : Fin 2) : f k p = (originalGaugeFrameUnitary S g frame p (coordinateBasis₂ j)) k := by
      have hp' : (θ : PhysicalPoint S → ℝ) p = (1 : ℝ) := hp
      simp only [f,hp',one_smul,M,originalGaugeInNormalizedBodyFrame]
    rw [show T = f 0 • c 0 + f 1 • c 1 by simp [T,Fin.sum_univ_two]]
    change restrictedFrame E frame p (g.map p (secA p)) =
      restrictedFrame E frame p (f 0 p • c 0 p + f 1 p • c 1 p)
    rw [hσ,map_add,map_smul,map_smul,hc 0,hc 1,hcoeff 0,hcoeff 1]
    change originalGaugeFrameUnitary S g frame p (coordinateBasis₂ j) = _
    simpa only [Fin.sum_univ_two] using
      (basis₂_linear_read (originalGaugeFrameUnitary S g frame p (coordinateBasis₂ j))).symm
  have hAt : B.val.val gσ q = B.val.val T q :=
    B.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hgσ.contMDiffAt.mdifferentiableAt (by simp))
      (hsum.contMDiffAt.mdifferentiableAt (by simp)) Filter.univ_mem hgerm
  have hadd : B.val.val T q = ∑ k : Fin 2, B.val.val (f k • c k) q := by
    rw [show T = f 0 • c 0 + f 1 • c 1 by simp [T,Fin.sum_univ_two],Fin.sum_univ_two]
    exact B.val.val.isCovariantDerivativeOnUniv.add
      ((hterm 0).contMDiffAt.mdifferentiableAt (by simp))
      ((hterm 1).contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ q)
  have hder (k : Fin 2) : mvfderiv (𝓡 4) (f k) q v = mvfderiv (𝓡 4) M q v k j := by
    have he : f k =ᶠ[𝓝 q] fun p => M p k j := by
      filter_upwards [θ.eventuallyEq_one] with p hp
      have hp' : (θ : PhysicalPoint S → ℝ) p = (1 : ℝ) := hp
      simp only [f,hp',one_smul]
    have hh : mvfderiv (𝓡 4) (f k) q = mvfderiv (𝓡 4) (fun p => M p k j) q := by
      unfold mvfderiv
      rw [he.mfderiv_eq]
      ext z
      rfl
    rw [hh]
    have h := constantCLM_mvfderiv (G := G) (matrixEntry₂ k j) M q
      (((hMS q hq).contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp))
    exact congrFun (congrArg DFunLike.coe h) v
  have hLeib (k : Fin 2) := B.property.1 (f k) (c k) (hf k) (hColB k) q v
  have h0 (k : Fin 2) : f k q = M q k j := by simp [f,θ.eventuallyEq_one.self_of_nhds]
  have hδ (k : Fin 2) : restrictedFrame E frame q (c k q) i = if i = k then 1 else 0 := by
    rw [show c k q = (restrictedFrame E frame q).symm (coordinateBasis₂ k) from
      chart_columns_read_at_one E frame q χb hχb.self_of_nhds k,
      LinearIsometryEquiv.apply_symm_apply]
    simp [coordinateBasis₂,EuclideanSpace.basisFun_apply,PiLp.single_apply,eq_comm]
  calc
    (M q * cutColumnMatrix E frame χa A q v) i j =
        (restrictedFrame E frame q (B.val.val gσ q v)) i := by
      let x := restrictedFrame E frame q (A.val.val secA q v)
      change (∑ k : Fin 2, M q i k * x k) = _
      rw [show B.val.val gσ q v = g.map q (A.val.val secA q v) from hg secA (hColA j) q v]
      have hRead : (originalGaugeFrameUnitary S g frame q x) i =
          (restrictedFrame E frame q (g.map q (A.val.val secA q v))) i := by
        change (restrictedFrame E frame q ((actualGaugeFiberUnitary S g q)
          ((restrictedFrame E frame q).symm x))) i = _
        rw [show (restrictedFrame E frame q).symm x = A.val.val secA q v from
          (restrictedFrame E frame q).symm_apply_apply _] <;> rfl
      calc
        _ = (originalGaugeFrameUnitary S g frame q x) i :=
          (normalized_frame_matrix_mulVec (originalGaugeFrameUnitary S g frame q) x i).symm
        _ = _ := hRead
    _ = ∑ k : Fin 2, (M q k j * (cutColumnMatrix E frame χb B q v) i k +
          mvfderiv (𝓡 4) M q v k j * (if i=k then 1 else 0)) := by
      rw [hAt,hadd, ContinuousLinearMap.sum_apply,map_sum]
      let l : SU2Model →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 2 => ℂ) i
      change l (∑ k : Fin 2, restrictedFrame E frame q (B.val.val (f k • c k) q v)) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      change (restrictedFrame E frame q (B.val.val (fun p => f k p • c k p) q v)) i = _
      rw [hLeib k,h0 k,hder k,map_add,map_smul,map_smul,PiLp.add_apply,PiLp.smul_apply,
        PiLp.smul_apply,hδ k] <;> rfl
    _ = (cutColumnMatrix E frame χb B q v * M q + mvfderiv (𝓡 4) M q v) i j := by
      rw [Matrix.add_apply,Matrix.mul_apply,Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        exact mul_comm _ _
      · simp [mul_ite,Finset.sum_ite_eq,eq_comm]
end OriginalClosedLoopGauge


section GaugeHolonomyAndJet

open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
open private coordinateBasis₂ matrixOfNativeEnd matrixOfNativeEnd_entry matrixOfNativeEnd_mul from
  KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

/-- Actual bundle gauge transport along the same original closed loops; none
of the matrix estimates requires extending the gauge off its true chart. -/
theorem the_same_actual_body_loops_transform_by_one_native_basepoint_gauge
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b a' b' : ASDAdjoint.CovariantTensor S.bundle 1)
    (F : NativeAffineAtomCharts S X a b) (F' : NativeAffineAtomCharts S X a' b')
    (g : ASDConfiguration.SmoothGauge S.bundle)
    (hg : ASDConfiguration.Intertwines S.bundle g (F.A 0) (F'.A 0))
    (hb : ActualNativeDirectionConjugates S g b b') :
    ∀ (t : ℝ) (q : PhysicalPoint S), q ∈ tsupport X.ζ → ∀ i : Fin X.arity,
      let G := originalGaugeInNormalizedBodyFrameGroup S g X.frameChart q
      nativeAffineLoopHolonomy S X a' b' F' q i t =
        G * nativeAffineLoopHolonomy S X a b F q i t * G⁻¹ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro t q hq i G
  let γ := fun r : ℝ => X.Q i (extChartAt (𝓡 4) X.baseChart q,r)
  let M := originalGaugeInNormalizedBodyFrame S g X.frameChart
  let Γ := fun r : ℝ => originalGaugeInNormalizedBodyFrameGroup S g X.frameChart (γ r)
  let DΓ := fun r : ℝ => mvfderiv (𝓡 4) M (γ r) (realCurveTangent (𝓡 4) γ r)
  let A := nativeAffineLoopCoefficient S X a b F q i t
  let B := nativeAffineLoopCoefficient S X a' b' F' q i t
  have hA := nativeAffineLoopCoefficient_is_su2 S X a b F q i t
  have hB := nativeAffineLoopCoefficient_is_su2 S X a' b' F' q i t
  have hΓCurv := X.smoothSlices i (extChartAt (𝓡 4) X.baseChart q)
  have hInter := the_true_base_intertwiner_intertwines_the_entire_native_affine_family
    S X a b a' b' F F' g hg hb t
  have hLoop (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      γ r ∈ originalWholeLoopImage S X :=
    Set.mem_iUnion.2 ⟨i,⟨(q,r),⟨hq,hr⟩,rfl⟩⟩
  have hΓ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => (Γ s : Matrix2)) (DΓ r) (Icc (0 : ℝ) 1) r := by
    have hLocated := X.actualLoopImage_in_normalizing_chart q hq i r hr
    have hM := (actual_normalized_gauge_from_true_bundle_gauge_is_smooth_on_frame S g X.frameChart
      (γ r) hLocated).contMDiffAt
        ((complementFrameDomain_open S.bundle X.frameChart).mem_nhds hLocated)
    exact (matrixAlongCurve_hasDerivAt (𝓡 4) M γ (hM.mdifferentiableAt (by simp))
      (hΓCurv.mdifferentiableAt (by simp))).hasDerivWithinAt
  have hEq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      matrixTimeExtend B r = (Γ r : Matrix2) * matrixTimeExtend A r * ((Γ r)⁻¹ : SU2) -
        DΓ r * ((Γ r)⁻¹ : SU2) := by
    have hfa := (F.C t).actualLoopPlateau (γ r) (hLoop r hr)
    have hfb := (F'.C t).actualLoopPlateau (γ r) (hLoop r hr)
    let v := realCurveTangent (𝓡 4) γ r
    have hqa : γ r ∈ complementFrameDomain S.bundle X.frameChart := by
      simpa only [F.frame t] using hfa.1
    have hColsA (j : Fin 2) : ASDConfiguration.SmoothSection S.bundle
        (cutColumn S.bundle X.frameChart (F.C t).χ j) := by
      simpa only [F.frame t] using (F.C t).colSmooth j
    have hColsB (j : Fin 2) : ASDConfiguration.SmoothSection S.bundle
        (cutColumn S.bundle X.frameChart (F'.C t).χ j) := by
      simpa only [F'.frame t] using (F'.C t).colSmooth j
    let A₀ := cutColumnMatrix S.bundle X.frameChart (F.C t).χ (F.A t) (γ r) v
    let B₀ := cutColumnMatrix S.bundle X.frameChart (F'.C t).χ (F'.A t) (γ r) v
    have hh : (Γ r : Matrix2) * A₀ = B₀ * (Γ r : Matrix2) + DΓ r :=
      the_original_bundle_intertwiner_gives_the_actual_body_gauge_product_rule S
        (F.A t) (F'.A t) g hInter X.frameChart (F.C t).χ (F'.C t).χ
          hColsA hColsB (γ r) hqa hfa.2.1 hfb.2.1 v
    have hi : (Γ r : Matrix2) * (((Γ r)⁻¹ : SU2) : Matrix2) = 1 := by
      change ((Γ r * (Γ r)⁻¹ : SU2) : Matrix2) = 1
      simp
    let rr : I := ⟨r,hr⟩
    have hA₀ : matrixTimeExtend A r = A₀ := by
      change matrixTimeExtend A (rr : ℝ) = A₀
      rw [matrixTimeExtend_coe]
      simp only [A,nativeAffineLoopCoefficient,curveCoefficientPath_apply,F.frame t,
        plateauMatrix,ContinuousLinearMap.smul_apply]
      change (F.C t).ψ (γ r) • A₀ = A₀
      rw [hfa.2.2,one_smul]
    have hB₀ : matrixTimeExtend B r = B₀ := by
      change matrixTimeExtend B (rr : ℝ) = B₀
      rw [matrixTimeExtend_coe]
      simp only [B,nativeAffineLoopCoefficient,curveCoefficientPath_apply,F'.frame t,
        plateauMatrix,ContinuousLinearMap.smul_apply]
      change (F'.C t).ψ (γ r) • B₀ = B₀
      rw [hfb.2.2,one_smul]
    rw [hA₀,hB₀]
    have hSub : B₀ * (Γ r : Matrix2) = (Γ r : Matrix2)*A₀ - DΓ r :=
      eq_sub_of_add_eq hh.symm
    calc
      B₀ = (B₀ * (Γ r : Matrix2)) * (((Γ r)⁻¹ : SU2) : Matrix2) := by
        rw [mul_assoc,hi,mul_one]
      _ = _ := by rw [hSub,sub_mul]
  have hh := nonflatMatrixHolonomy_gauge A B hA hB Γ DΓ hΓ hEq
  have hzero : γ 0 = q := (X.commonBase q hq i).1
  have hone : γ 1 = q := (X.commonBase q hq i).2
  have hΓ0 : Γ 0 = G := by dsimp only [Γ,G]; rw [hzero]
  have hΓ1 : Γ 1 = G := by dsimp only [Γ,G]; rw [hone]
  rw [hΓ0,hΓ1] at hh
  exact hh

def actualNativeBodyFiberAdjointGauge
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDConfiguration.SmoothGauge S.bundle)
    (frame q : PhysicalPoint S) :
    ASDAdjoint.Fiber S.bundle q ≃ₗᵢ[ℝ] ASDAdjoint.Fiber S.bundle q :=
  let U := restrictedFrame S.bundle frame q
  let V := (actualGaugeFiberUnitary S g q).symm.trans U
  (adjointConjugation S.bundle q U).trans (adjointConjugation S.bundle q V).symm

private theorem actual_native_body_fiber_adjoint_gauge_reads_the_same_endomorphism
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDConfiguration.SmoothGauge S.bundle)
    (frame q : PhysicalPoint S) (J : ASDAdjoint.Fiber S.bundle q) :
    ASDAdjoint.AdjointFiber.toEnd _ (actualNativeBodyFiberAdjointGauge S g frame q J) =
      (g.map q).toContinuousLinearMap.comp
        ((ASDAdjoint.AdjointFiber.toEnd _ J).comp (g.map q).symm.toContinuousLinearMap) := by
  let U := restrictedFrame S.bundle frame q
  let V := (actualGaugeFiberUnitary S g q).symm.trans U
  have hV := congrFun (adjointConjugation_symm_full_value S.bundle q V)
    ((adjointConjugation S.bundle q U) J)
  have hU := congrFun (adjointConjugation_full_value S.bundle q U) J
  change ASDAdjoint.AdjointFiber.toEnd _ ((adjointConjugation S.bundle q V).symm
    ((adjointConjugation S.bundle q U) J)) = _
  rw [hV,hU]
  apply ContinuousLinearMap.ext
  intro w
  change V.symm (U (ASDAdjoint.AdjointFiber.toEnd _ J (U.symm (V w)))) = _
  simp only [V,LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Link the actual matrix diagonal action to the same native adjoint fiber map. -/
private theorem actualGauge_normalized_model_read_conjugates_exactly
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDConfiguration.SmoothGauge S.bundle)
    (frame q : PhysicalPoint S) (z : AtomModel) :
    let H := originalGaugeInNormalizedBodyFrameGroup S g frame q
    let f := normalizedActualAdjointFrame S.bundle frame q
    ASDAdjoint.modelMatrix (f (actualNativeBodyFiberAdjointGauge S g frame q (f.symm z))) =
      (H : Matrix2) * ASDAdjoint.modelMatrix z * (H⁻¹ : SU2) := by
  dsimp only
  let U := restrictedFrame S.bundle frame q
  let V := (actualGaugeFiberUnitary S g q).symm.trans U
  let T := originalGaugeFrameUnitary S g frame q
  let H := originalGaugeInNormalizedBodyFrameGroup S g frame q
  let L : ASDAdjoint.EndModel := T.toContinuousLinearEquiv.toContinuousLinearMap
  let R : ASDAdjoint.EndModel := T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : matrixOfNativeEnd L = (H : Matrix2) := by
    ext i j
    rw [matrixOfNativeEnd_entry]
    rfl
  have hLR : matrixOfNativeEnd L * matrixOfNativeEnd R = (1 : Matrix2) := by
    rw [← matrixOfNativeEnd_mul]
    have hx : L * R = (1 : ASDAdjoint.EndModel) := by
      apply ContinuousLinearMap.ext
      intro z
      exact T.apply_symm_apply z
    rw [hx]
    ext i j
    rw [matrixOfNativeEnd_entry]
    simp [coordinateBasis₂,EuclideanSpace.basisFun_apply,PiLp.single_apply,eq_comm,Matrix.one_apply]
  have hR : matrixOfNativeEnd R = ((H⁻¹ : SU2) : Matrix2) := by
    rw [hL] at hLR
    have hinv : ((H⁻¹ : SU2) : Matrix2) * (H : Matrix2) = 1 := by
      change ((H⁻¹ * H : SU2) : Matrix2) = 1
      simp
    calc
      matrixOfNativeEnd R = (((H⁻¹ : SU2) : Matrix2) * (H : Matrix2)) * matrixOfNativeEnd R := by
        rw [hinv,one_mul]
      _ = _ := by rw [mul_assoc,hLR,mul_one]
  have hModel (w : AtomModel) :
      ASDAdjoint.modelMatrix w = matrixOfNativeEnd (ASDAdjoint.AdjointFiber.toEnd SU2Model w) := by
    ext i j
    rw [matrixOfNativeEnd_entry]
    rfl
  have hz := congrFun (adjointConjugation_transition_full_value S.bundle q V U) z
  rw [hModel,hModel]
  change matrixOfNativeEnd (ASDAdjoint.AdjointFiber.toEnd SU2Model
    (adjointConjugation S.bundle q U ((adjointConjugation S.bundle q V).symm
      ((adjointConjugation S.bundle q U) ((adjointConjugation S.bundle q U).symm z))))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,hz]
  have hT : V.symm.trans U = T := by
    ext x
    rfl
  rw [hT]
  change matrixOfNativeEnd (L * ASDAdjoint.AdjointFiber.toEnd SU2Model z * R) = _
  rw [matrixOfNativeEnd_mul,matrixOfNativeEnd_mul,hL,hR]
end GaugeHolonomyAndJet


section ActualAxisFreeFiberGaugeAction
open KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation

/-- The affine-direction hypothesis is exactly the actual fiberwise adjoint
push-forward of a native 1-form, independent of coordinates in its reading. -/
theorem actual_native_direction_conjugates_iff_the_same_physical_fiber_adjoint_action
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDConfiguration.SmoothGauge S.bundle)
    (frame : PhysicalPoint S) (b b' : ASDAdjoint.CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts
    ActualNativeDirectionConjugates S g b b' ↔
      ∀ (q : PhysicalPoint S) (v : TangentSpace (𝓡 4) q),
        b' q (fun _ => v) = actualNativeBodyFiberAdjointGauge S g frame q (b q (fun _ => v)) := by
  letI := S.completion.ambientCharts
  constructor
  · intro h q v
    let B := b q (fun _ => v)
    let B' := b' q (fun _ => v)
    let A := actualNativeBodyFiberAdjointGauge S g frame q
    change B' = A B
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _ B' = ASDAdjoint.AdjointFiber.toEnd _ (A B)
    rw [actual_native_body_fiber_adjoint_gauge_reads_the_same_endomorphism S g frame q B]
    apply ContinuousLinearMap.ext
    intro w
    let w' := (g.map q).symm w
    change ASDAdjoint.AdjointFiber.toEnd _ B' w =
      g.map q (ASDAdjoint.AdjointFiber.toEnd _ B w')
    calc
      _ = ASDAdjoint.AdjointFiber.toEnd _ B' (g.map q w') :=
        congrArg (fun x => ASDAdjoint.AdjointFiber.toEnd _ B' x) ((g.map q).apply_symm_apply w).symm
      _ = _ := h q v w'
  · intro h q v w
    let B := b q (fun _ => v)
    let B' := b' q (fun _ => v)
    let A := actualNativeBodyFiberAdjointGauge S g frame q
    have hB : B' = A B := h q v
    change ASDAdjoint.AdjointFiber.toEnd _ B' (g.map q w) =
      g.map q (ASDAdjoint.AdjointFiber.toEnd _ B w)
    rw [hB, actual_native_body_fiber_adjoint_gauge_reads_the_same_endomorphism S g frame q B]
    change g.map q (ASDAdjoint.AdjointFiber.toEnd _ B ((g.map q).symm (g.map q w))) =
      g.map q (ASDAdjoint.AdjointFiber.toEnd _ B w)
    rw [ContinuousLinearEquiv.symm_apply_apply]
end ActualAxisFreeFiberGaugeAction

end KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet
namespace KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

section NativeGaugeBodyJetResult
open Asymptotics
open private modelMatrixOfNormalizedAdjoint_injective from
  KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
open private actualQuadraticError_gives_fderiv from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open scoped _root_.Topology

private theorem actual_native_loop_duhamel_is_endpoint_derivative
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b)
    (q : PhysicalPoint S) (i : Fin X.arity) :
    HasDerivAt (fun t => (nativeAffineLoopHolonomy S X a b F q i t : Matrix2))
      (nativeAffineLoopDuhamel S X a b F q i) 0 := by
  let C : ℝ := 64 * ‖nativeInsertedLoopCoefficient S X a b F q i‖ ^ (2 : ℕ)
  let H (t : ℝ) : Matrix2 := nativeAffineLoopHolonomy S X a b F q i t
  let D := nativeAffineLoopDuhamel S X a b F q i
  let T : ℝ →L[ℝ] Matrix2 := (ContinuousLinearMap.id ℝ ℝ).smulRight D
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hR (t : ℝ) : ‖H (0+t) - H 0 - T t‖ ≤ C * ‖t‖ ^ (2 : ℕ) := by
    rw [zero_add]
    change ‖H t - H 0 - t • D‖ ≤ C * ‖t‖ ^ (2 : ℕ)
    exact the_same_closed_native_loop_has_its_signed_endpoint_quadratic_remainder S X a b F q i t
  have hd := (actualQuadraticError_gives_fderiv H 0 T C hC hR).hasDerivAt
  change HasDerivAt H ((1 : ℝ) • D) 0 at hd
  rw [one_smul] at hd
  exact hd

private theorem actual_body_adjoint_value_has_actual_duhamel_chain_derivative
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (F : NativeAffineAtomCharts S X a b)
    (q : PhysicalPoint S) :
    let U := (normalizedActualAdjointFrame S.bundle X.frameChart q).symm
    let H := fun t i => nativeAffineLoopHolonomy S X a b F q i t
    let D := fun i => nativeAffineLoopDuhamel S X a b F q i
    HasDerivAt (fun t => U (X.Φ (H t)))
      (U (fderiv ℝ X.Φambient (fun i => (H 0 i : Matrix2)) D)) 0 := by
  dsimp only
  let U := (normalizedActualAdjointFrame S.bundle X.frameChart q).symm
  let H := fun t i => nativeAffineLoopHolonomy S X a b F q i t
  let D := fun i => nativeAffineLoopDuhamel S X a b F q i
  let Hm (t : ℝ) (i : Fin X.arity) : Matrix2 := H t i
  have hH : HasDerivAt Hm D 0 :=
    hasDerivAt_pi.2 fun i => actual_native_loop_duhamel_is_endpoint_derivative S X a b F q i
  have hΦ : HasDerivAt (fun t => X.Φambient (Hm t))
      (fderiv ℝ X.Φambient (Hm 0) D) 0 :=
    (X.smoothΦ.differentiable (by simp) (Hm 0)).hasFDerivAt.comp_hasDerivAt 0 hH
  have hU : HasDerivAt (fun t => U (X.Φambient (Hm t)))
      (U (fderiv ℝ X.Φambient (Hm 0) D)) 0 :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hΦ
  have hVal : (fun t => U (X.Φambient (Hm t))) = (fun t => U (X.Φ (H t))) :=
    funext fun t => congrArg U (X.stableΦ (H t))
  exact hVal ▸ hU

/-- The original genuine fixed-bundle S gauge acts on both the value and its
first variation, using the one actual basepoint gauge for every closed loop. -/
theorem the_same_actual_body_affine_first_jet_is_native_gauge_covariant
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b a' b' : ASDAdjoint.CovariantTensor S.bundle 1)
    (F : NativeAffineAtomCharts S X a b) (F' : NativeAffineAtomCharts S X a' b')
    (g : ASDConfiguration.SmoothGauge S.bundle)
    (hg : ASDConfiguration.Intertwines S.bundle g (F.A 0) (F'.A 0))
    (hb : ActualNativeDirectionConjugates S g b b') :
    letI := S.completion.ambientCharts
    ∀ (q : PhysicalPoint S) (v : Fin 2 → TangentSpace (𝓡 4) q),
      let G := actualNativeBodyFiberAdjointGauge S g X.frameChart q
      (∀ t : ℝ, physicalBodyAffineValue S X a' b' F' t q v =
        G (physicalBodyAffineValue S X a b F t q v)) ∧
      physicalBodyAffineDirection S X a' b' F' q v =
        G (physicalBodyAffineDirection S X a b F q v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q v G
  let U := normalizedActualAdjointFrame S.bundle X.frameChart q
  let H := fun t i => nativeAffineLoopHolonomy S X a b F q i t
  let H' := fun t i => nativeAffineLoopHolonomy S X a' b' F' q i t
  let D := fun i => nativeAffineLoopDuhamel S X a b F q i
  let D' := fun i => nativeAffineLoopDuhamel S X a' b' F' q i
  by_cases hq : q ∈ tsupport X.ζ
  · let Γ := originalGaugeInNormalizedBodyFrameGroup S g X.frameChart q
    have hdiag (t : ℝ) : H' t = fun i => Γ * H t i * Γ⁻¹ := funext
      (the_same_actual_body_loops_transform_by_one_native_basepoint_gauge S X a b a' b' F F' g hg hb t q hq)
    have hAdj (t : ℝ) : U.symm (X.Φ (H' t)) = G (U.symm (X.Φ (H t))) := by
      apply U.injective
      apply modelMatrixOfNormalizedAdjoint_injective
      rw [U.apply_symm_apply,hdiag t,X.equivariantΦ]
      exact (actualGauge_normalized_model_read_conjugates_exactly S g X.frameChart q (X.Φ (H t))).symm
    let j := fun t => U.symm (X.Φ (H t))
    let j' := fun t => U.symm (X.Φ (H' t))
    let d := U.symm (fderiv ℝ X.Φambient (fun i => (H 0 i : Matrix2)) D)
    let d' := U.symm (fderiv ℝ X.Φambient (fun i => (H' 0 i : Matrix2)) D')
    have hd : HasDerivAt j d 0 :=
      actual_body_adjoint_value_has_actual_duhamel_chain_derivative S X a b F q
    have hd' : HasDerivAt j' d' 0 :=
      actual_body_adjoint_value_has_actual_duhamel_chain_derivative S X a' b' F' q
    let Gₗ := G.toContinuousLinearEquiv.toContinuousLinearMap
    have hGd : HasDerivAt (fun t => G (j t)) (G d) 0 :=
      Gₗ.hasFDerivAt.comp_hasDerivAt 0 hd
    have hGd' : HasDerivAt j' (G d) 0 := by
      let hE : j' =ᶠ[𝓝 0] (fun t => G (j t)) := Filter.Eventually.of_forall hAdj
      exact hGd.congr_of_eventuallyEq hE
    have hD : d' = G d := hd'.unique hGd'
    constructor
    · intro t
      change X.ζ q • (X.η q).smulRight (j' t) v =
        G (X.ζ q • (X.η q).smulRight (j t) v)
      simp only [ContinuousAlternatingMap.smulRight_apply,map_smul]
      have hh : j' t = G (j t) := hAdj t
      rw [hh]
    · change X.ζ q • (X.η q).smulRight d' v = G (X.ζ q • (X.η q).smulRight d v)
      simp only [ContinuousAlternatingMap.smulRight_apply,map_smul]
      rw [hD]
  · have hz : X.ζ q = 0 := Function.notMem_support.mp fun h => hq (subset_closure h)
    constructor
    · intro t
      simp [physicalBodyAffineValue,KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom.localBodyAtom,hz,ContinuousAlternatingMap.smul_apply]
    · simp [physicalBodyAffineDirection,KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom.localBodyAtom,hz,ContinuousAlternatingMap.smul_apply]
end NativeGaugeBodyJetResult


section GenuinePhysicalDirectionGaugeReceiver
/-- A physical smooth gauge and its actual adjoint push-forward of the native
direction act on the same value and compact body's first jet. The base
labels and the chart/closed loops are not changed. -/
theorem actual_fiber_gauge_pushforward_transports_the_same_body_affine_first_jet
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (a b a' b' : ASDAdjoint.CovariantTensor S.bundle 1)
    (F : NativeAffineAtomCharts S X a b) (F' : NativeAffineAtomCharts S X a' b')
    (g : ASDConfiguration.SmoothGauge S.bundle)
    (hg : ASDConfiguration.Intertwines S.bundle g (F.A 0) (F'.A 0)) :
    letI := S.completion.ambientCharts
    (∀ (q : PhysicalPoint S) (v : TangentSpace (𝓡 4) q),
      b' q (fun _ => v) = actualNativeBodyFiberAdjointGauge S g X.frameChart q (b q (fun _ => v))) →
    ∀ (q : PhysicalPoint S) (v : Fin 2 → TangentSpace (𝓡 4) q),
      let G := actualNativeBodyFiberAdjointGauge S g X.frameChart q
      (∀ t : ℝ, physicalBodyAffineValue S X a' b' F' t q v =
        G (physicalBodyAffineValue S X a b F t q v)) ∧
      physicalBodyAffineDirection S X a' b' F' q v =
        G (physicalBodyAffineDirection S X a b F q v) := by
  letI := S.completion.ambientCharts
  intro h
  exact the_same_actual_body_affine_first_jet_is_native_gauge_covariant S X a b a' b' F F' g hg
    ((actual_native_direction_conjugates_iff_the_same_physical_fiber_adjoint_action
      S g X.frameChart b b').2 h)
end GenuinePhysicalDirectionGaugeReceiver

end KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet

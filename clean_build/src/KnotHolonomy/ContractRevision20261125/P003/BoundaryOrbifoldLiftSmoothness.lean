import KnotHolonomy.ContractRevision20261125.P003.BoundaryEndAdjointConnection

/-!
Smoothness off the axis of the original literal orbifold adjoint lift.
Only original smooth global test sections, frame_evaluation_smooth and
frame_conjugation are used. No smoothness property of fiberIsometry is
postulated. At each point two test sections have identity frame matrix;
the adjoint matrix is the smooth action matrix times its local inverse.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryOrbifoldLiftSmoothness
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open BoundaryEndAdjointConnection

section MatrixCalculus
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem complex_mul_contMDiffAt {f g : M → ℂ} {p : M}
    (hf : ContMDiffAt I 𝓘(ℝ,ℂ) ∞ f p)
    (hg : ContMDiffAt I 𝓘(ℝ,ℂ) ∞ g p) :
    ContMDiffAt I 𝓘(ℝ,ℂ) ∞ (fun y => f y * g y) p := by
  have hmul : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.1 * q.2) := contDiff_mul
  exact hmul.comp_contMDiffAt (hf.prodMk_space hg)

theorem matrix2_det_contMDiffAt {f : M → Matrix2} {p : M}
    (hf : ContMDiffAt I 𝓘(ℝ,Matrix2) ∞ f p) :
    ContMDiffAt I 𝓘(ℝ,ℂ) ∞ (fun y => (f y).det) p := by
  have he (i j : Fin 2) := (contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hf i)) j
  simpa only [Matrix.det_fin_two] using
    (complex_mul_contMDiffAt I (he 0 0) (he 1 1)).sub
      (complex_mul_contMDiffAt I (he 0 1) (he 1 0))

theorem matrix2_inv_contMDiffAt {f : M → Matrix2} {p : M}
    (hf : ContMDiffAt I 𝓘(ℝ,Matrix2) ∞ f p) (hd : (f p).det ≠ 0) :
    ContMDiffAt I 𝓘(ℝ,Matrix2) ∞ (fun y => (f y)⁻¹) p := by
  have he (i j : Fin 2) := (contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hf i)) j
  have hdet := matrix2_det_contMDiffAt I hf
  have hinv : ContMDiffAt I 𝓘(ℝ,ℂ) ∞ (fun y => ((f y).det)⁻¹) p :=
    (contDiffAt_inv ℝ hd).comp_contMDiffAt (f := fun y => (f y).det) (x := p) hdet
  have hadj : ContMDiffAt I 𝓘(ℝ,Matrix2) ∞ (fun y => (f y).adjugate) p := by
    apply contMDiffAt_pi_space.mpr
    intro i
    apply contMDiffAt_pi_space.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    all_goals first | exact he 1 1 | exact (he 0 1).neg | exact (he 1 0).neg | exact he 0 0
  apply contMDiffAt_pi_space.mpr
  intro i
  apply contMDiffAt_pi_space.mpr
  intro j
  have hij := complex_mul_contMDiffAt I hinv
    ((contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hadj i)) j)
  simpa [Matrix.inv_def, Ring.inverse_eq_inv] using hij

theorem matrix2_mul_contMDiffAt {f g : M → Matrix2} {p : M}
    (hf : ContMDiffAt I 𝓘(ℝ,Matrix2) ∞ f p)
    (hg : ContMDiffAt I 𝓘(ℝ,Matrix2) ∞ g p) :
    ContMDiffAt I 𝓘(ℝ,Matrix2) ∞ (fun y => f y * g y) p := by
  apply contMDiffAt_pi_space.mpr
  intro i
  apply contMDiffAt_pi_space.mpr
  intro j
  change ContMDiffAt I 𝓘(ℝ,ℂ) ∞ (fun y => ∑ k : Fin 2, f y i k * g y k j) p
  exact contMDiffAt_finsetSum (fun k _ =>
    complex_mul_contMDiffAt I ((contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hf i)) k)
      ((contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hg k)) j))

/-- Recovering a matrix from two independent smooth test columns is a
local calculus theorem. Invertibility is proved by the identity value. -/
theorem matrix_smooth_of_test_columns (m h a : M → Matrix2) (p : M)
    (hh : ContMDiffAt I 𝓘(ℝ,Matrix2) ∞ h p)
    (ha : ContMDiffAt I 𝓘(ℝ,Matrix2) ∞ a p)
    (hhp : h p = 1) (hm : ∀ y, a y = m y * h y) :
    ContMDiffAt I 𝓘(ℝ,Matrix2) ∞ m p := by
  have hd : (h p).det ≠ 0 := by rw [hhp, Matrix.det_one]; exact one_ne_zero
  have hi := matrix2_inv_contMDiffAt I hh hd
  have hn : ∀ᶠ y in 𝓝 p, (h y).det ≠ 0 :=
    (matrix2_det_contMDiffAt I hh).continuousAt.eventually
      ((isOpen_ne : IsOpen {w : ℂ | w ≠ 0}).mem_nhds hd)
  apply (matrix2_mul_contMDiffAt I ha hi).congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  rw [hm y]
  exact (Matrix.mul_nonsing_inv_cancel_right (h y) (m y) (isUnit_iff_ne_zero.mpr hy)).symm

end MatrixCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

def modelRead : Matrix2 →L[ℝ] AdjointModel :=
  BoundaryAdjointModel.modelIdentification.val.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    matrixRead

@[simp] theorem modelRead_modelMatrix (v : AdjointModel) : modelRead (modelMatrix v) = v := by
  change BoundaryAdjointModel.modelIdentification.val.symm (matrixRead (modelMatrix v)) = v
  rw [← BoundaryAdjointModel.modelIdentification.property v, matrixRead_toMatrix,
    LinearIsometryEquiv.symm_apply_apply]

theorem orbifold_frame_action (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : OrbifoldChart E n omega) (z : OffAxisSource (G := G) n C.chart)
    (T : Fiber E (coverPoint n C.chart z)) (v : E.Fiber (coverPoint n C.chart z)) :
    C.unitaryFrame z (AdjointFiber.toEnd _ T v) =
      matrixAction (modelMatrix (C.fiberIsometry z T)) (C.unitaryFrame z v) := by
  apply PiLp.ext
  intro i
  have h := BoundaryAtlasColourIsotropy.modelEnd_apply
    (C.fiberIsometry z T) (C.unitaryFrame z v) i
  rw [C.frame_conjugation z T] at h
  change C.unitaryFrame z
    (AdjointFiber.toEnd _ T ((C.unitaryFrame z).symm (C.unitaryFrame z v))) i = _ at h
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

theorem localLift_subtype_matrix_smooth (E : FramedSU2Bundle.{u} d G)
    (J : Geometry E) {n : ℕ} {omega : ℝ} (C : OrbifoldChart E n omega)
    (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E J T) :
    let U : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) n C.chart,C.offAxis_open⟩
    ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,Matrix2) ∞
      (fun z : U => modelMatrix (C.fiberIsometry z (T (coverPoint n C.chart z)))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let U : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) n C.chart,C.offAxis_open⟩
  change ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,Matrix2) ∞
    (fun z : U => modelMatrix (C.fiberIsometry z (T (coverPoint n C.chart z))))
  intro z0
  classical
  have hchoice : ∀ j : Fin 2, ∃ s : OriginalSection E,
      SmoothOriginalSection E s ∧ s (coverPoint n C.chart z0) =
        (C.unitaryFrame z0).symm (standardVector j) := by
    intro j
    exact BoundarySmoothSectionValue.exists_smooth_value E (coverPoint n C.chart z0)
      ((C.unitaryFrame z0).symm (standardVector j))
  choose s hs hvalue using hchoice
  let Hm : U → Matrix2 := fun z i j => C.unitaryFrame z (s j (coverPoint n C.chart z)) i
  let Nm : U → Matrix2 := fun z i j => C.unitaryFrame z
    (AdjointFiber.toEnd _ (T (coverPoint n C.chart z)) (s j (coverPoint n C.chart z))) i
  let Mm : U → Matrix2 := fun z => modelMatrix (C.fiberIsometry z (T (coverPoint n C.chart z)))
  have hH : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,Matrix2) ∞ Hm := by
    intro z
    apply contMDiffAt_pi_space.mpr
    intro i
    apply contMDiffAt_pi_space.mpr
    intro j
    exact (PiLp.proj 2 (fun _ : Fin 2 => ℂ) i : SU2Model →L[ℝ] ℂ).contDiff.comp_contMDiffAt
      ((C.frame_evaluation_smooth (s j) (hs j)).contMDiffAt (x := z))
  have hN : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,Matrix2) ∞ Nm := by
    intro z
    apply contMDiffAt_pi_space.mpr
    intro i
    apply contMDiffAt_pi_space.mpr
    intro j
    exact (PiLp.proj 2 (fun _ : Fin 2 => ℂ) i : SU2Model →L[ℝ] ℂ).contDiff.comp_contMDiffAt
      ((C.frame_evaluation_smooth
        (fun q => AdjointFiber.toEnd _ (T q) (s j q))
        (smoothAdjointAction E J T (s j) hT (hs j))).contMDiffAt (x := z))
  have hH0 : Hm z0 = 1 := by
    ext i j
    change C.unitaryFrame z0 (s j (coverPoint n C.chart z0)) i = (1 : Matrix2) i j
    rw [hvalue j, LinearIsometryEquiv.apply_symm_apply]
    simp [standardVector, Matrix.one_apply]
  have hfactor : ∀ z, Nm z = Mm z * Hm z := by
    intro z
    ext i j
    have h := congrArg (fun v : SU2Model => v i)
      (orbifold_frame_action E C z (T (coverPoint n C.chart z))
        (s j (coverPoint n C.chart z)))
    exact h
  exact matrix_smooth_of_test_columns 𝓘(ℝ,Model 4) Mm Hm Nm z0
    hH.contMDiffAt hN.contMDiffAt hH0 hfactor

theorem localLift_subtype_smooth (E : FramedSU2Bundle.{u} d G)
    (J : Geometry E) {n : ℕ} {omega : ℝ} (C : OrbifoldChart E n omega)
    (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E J T) :
    let U : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) n C.chart,C.offAxis_open⟩
    ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,AdjointModel) ∞
      (fun z : U => C.fiberIsometry z (T (coverPoint n C.chart z))) := by
  have h := modelRead.contDiff.comp_contMDiff (localLift_subtype_matrix_smooth E J C T hT)
  simpa only [Function.comp_def, modelRead_modelMatrix] using h

/-- The literal original zero-totalized localLift is smooth on precisely
its original off-axis domain. This does not assert axis extension. -/
theorem localLift_contDiffOn (E : FramedSU2Bundle.{u} d G)
    (J : Geometry E) {n : ℕ} {omega : ℝ} (C : OrbifoldChart E n omega)
    (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E J T) :
    ContDiffOn ℝ ∞ (ASDAdjoint.localLift E C T) (OffAxisSource (G := G) n C.chart) := by
  let U : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) n C.chart,C.offAxis_open⟩
  have hsub : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,AdjointModel) ∞
      (fun z : U => ASDAdjoint.localLift E C T z.val) := by
    apply (localLift_subtype_smooth E J C T hT).congr
    intro z
    unfold ASDAdjoint.localLift
    exact dite_eq_left (show z.val ∈ OffAxisSource (G := G) n C.chart from z.property)
  intro z hz
  exact ((contMDiffAt_subtype_iff (U := U)).mp
    (hsub.contMDiffAt (x := ⟨z,hz⟩))).contDiffAt.contDiffWithinAt

#print axioms localLift_subtype_matrix_smooth
#print axioms localLift_contDiffOn

end KnotHolonomy.ContractRevision20261125.P003.BoundaryOrbifoldLiftSmoothness

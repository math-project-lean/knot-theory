import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.ReadingRealComponentsOfThePhysicalConnectionGivesTheOrderedQuaternionCurvatureOfItsFirstJet

universe u


private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev MatrixForm := Space →L[ℝ] Matrix2
private abbrev Q := Quaternion ℝ
private abbrev Jet := PiLp 2 (fun _ : Fin 4 => Space)

private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)

private def imaginaryCoordinate (k : Fin 3) : Q →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := ![(fun q : Q => q.imI), (fun q => q.imJ), (fun q => q.imK)] k
      map_add' := by
        intro q r
        fin_cases k <;> rfl
      map_smul' := by
        intro c q
        fin_cases k <;> rfl }

private def assembleImaginary : (Fin 3 → ℝ) →L[ℝ] Q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨0, x 0, x 1, x 2⟩
      map_add' := by
        intro x y
        apply Quaternion.ext <;> simp
      map_smul' := by
        intro c x
        apply Quaternion.ext <;> simp }

private def readComponents (ψ : Matrix2 →L[ℝ] Q) (k : Fin 3) : MatrixForm →L[ℝ] Space :=
  ∑ i : Fin 3,
    ((imaginaryCoordinate k).comp
      (ψ.comp (ContinuousLinearMap.apply ℝ Matrix2 (axis i)))).smulRight (axis i)

/-- The output at each spatial index reads the original matrix form on that basis vector. -/
private theorem readComponents_apply
    (ψ : Matrix2 →L[ℝ] Q) (w : MatrixForm) (k j : Fin 3) :
    readComponents ψ k w j = imaginaryCoordinate k (ψ (w (axis j))) := by
  change (EuclideanSpace.proj j) (readComponents ψ k w) = _
  unfold readComponents
  rw [sum_apply, map_sum]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · have hj : (EuclideanSpace.proj j) (axis j) = 1 := by
      change EuclideanSpace.single j (1 : ℝ) j = 1
      simp
    rw [hj, mul_one]
  · intro i _ hij
    have hz : (EuclideanSpace.proj j) (axis i) = 0 := by
      change EuclideanSpace.single i (1 : ℝ) j = 0
      simp [Ne.symm hij]
    rw [hz, mul_zero]
  · simp

private theorem read_on_axis
    (ψ : Matrix2 →L[ℝ] Q) (w : MatrixForm) (j : Fin 3)
    (hreal : (ψ (w (axis j))).re = 0) :
    assembleImaginary (fun k => readComponents ψ k w j) = ψ (w (axis j)) := by
  simp only [readComponents_apply]
  apply Quaternion.ext
  · exact hreal.symm
  · rfl
  · rfl
  · rfl

/-- Linearity in the tangent vector extends the three basis readings to every vector. -/
private theorem read_on_vector
    (ψ : Matrix2 →L[ℝ] Q) (w : MatrixForm) (v : Space)
    (hreal : (ψ (w v)).re = 0) :
    assembleImaginary (fun k => ∑ i : Fin 3, v i * readComponents ψ k w i) = ψ (w v) := by
  have hvector : (∑ i : Fin 3, v i • axis i) = v := by
    simpa only [axis, ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  have hcoord (k : Fin 3) :
      ∑ i : Fin 3, v i * readComponents ψ k w i = imaginaryCoordinate k (ψ (w v)) := by
    let L := (imaginaryCoordinate k).comp (ψ.comp w)
    change (∑ i : Fin 3, v i • readComponents ψ k w i) = L v
    calc
      _ = ∑ i : Fin 3, v i • L (axis i) := by
        simp only [readComponents_apply, L, ContinuousLinearMap.comp_apply]
      _ = L (∑ i : Fin 3, v i • axis i) := by rw [map_sum]; simp only [map_smul]
      _ = L v := congrArg L hvector
  simp only [hcoord]
  apply Quaternion.ext
  · exact hreal.symm
  · rfl
  · rfl
  · rfl

/-- Differentiating the basis evaluation keeps both the derivative and evaluation slots. -/
private theorem read_axis_derivative
    (ψ : Matrix2 →L[ℝ] Q) (A₀ : Space → MatrixForm) (hA₀ : ContDiff ℝ 1 A₀)
    (hreal : ∀ p v, (ψ (A₀ p v)).re = 0) (p v : Space) (j : Fin 3) :
    assembleImaginary (fun k => fderiv ℝ (readComponents ψ k ∘ A₀) p v j) =
      fderiv ℝ (fun y => ψ.comp (A₀ y)) p v (axis j) := by
  let a : Space → Space →L[ℝ] Q := fun y => ψ.comp (A₀ y)
  let b (k : Fin 3) : Space → Space := readComponents ψ k ∘ A₀
  let coord : Space →L[ℝ] ℝ := EuclideanSpace.proj j
  have hA : DifferentiableAt ℝ A₀ p := hA₀.differentiable (by norm_num) p
  have ha : DifferentiableAt ℝ a p :=
    ((ContinuousLinearMap.compL ℝ Space Matrix2 Q ψ).hasFDerivAt.comp p
      hA.hasFDerivAt).differentiableAt
  have hb (k : Fin 3) : DifferentiableAt ℝ (b k) p :=
    ((readComponents ψ k).hasFDerivAt.comp p hA.hasFDerivAt).differentiableAt
  let L : Space →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi (fun k => coord.comp (fderiv ℝ (b k) p))
  have hcoords : HasFDerivAt (fun y k => coord (b k y)) L p :=
    hasFDerivAt_pi.mpr (fun k => coord.hasFDerivAt.comp p (hb k).hasFDerivAt)
  have hread :
      (fun y => assembleImaginary (fun k => coord (b k y))) = fun y => a y (axis j) :=
    funext (fun y => read_on_axis ψ (A₀ y) j (hreal y (axis j)))
  have h₁ := assembleImaginary.hasFDerivAt.comp p hcoords
  have h₂ : HasFDerivAt (fun y => a y (axis j)) ((fderiv ℝ a p).flip (axis j)) p := by
    simpa using ha.hasFDerivAt.clm_apply (hasFDerivAt_const (axis j) p)
  change HasFDerivAt (fun y => assembleImaginary (fun k => coord (b k y)))
    (assembleImaginary.comp L) p at h₁
  rw [hread] at h₁
  exact congrArg (fun T : Space →L[ℝ] Q => T v) (h₁.unique h₂)

/-- The value slot and all three directional slots come from the same representative. -/
private theorem jet_slots {μ : Measure Space} (x : Lp Jet 2 μ) (b : Space → Space)
    (h : ⇑x =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
        (b p) (fun i => fderiv ℝ b p (axis i))) : Jet)) :
    ∀ᵐ p ∂μ, x p 0 = b p ∧ ∀ i : Fin 3, x p i.succ = fderiv ℝ b p (axis i) := by
  filter_upwards [h] with p hp
  rw [hp]
  simp only [Fin.cases_zero, Fin.cases_succ]
  exact ⟨True.intro, fun _ => True.intro⟩

theorem the_three_real_linear_matrix_components_read_the_same_physical_field_derivative_and_curvature :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let W := E →L[ℝ] Matrix2
      let dir := fun (z : H) (p v : E) => ∑ i : Fin 3, v i * z p 0 i
      let Q₀ := Quaternion ℝ
      let q₃ := fun (r : ℝ) (x : Fin 3 → ℝ) => (⟨r, x 0, x 1, x 2⟩ : Q₀)
      let V₃ := Fin 3 → H
      let field := fun (a : V₃) (p v : E) => q₃ 0 (fun i => dir (a i) p v)
      let A := fun (a : V₃) (p : E) (j : Fin 3) => q₃ 0 (fun i => a i p 0 j)
      let curv := fun (a : V₃) (p : E) (i j : Fin 3) =>
        q₃ 0 (fun k => a k p i.succ j) - q₃ 0 (fun k => a k p j.succ i) +
          (A a p i * A a p j - A a p j * A a p i)
    ∀ ψ : Matrix2 →L[ℝ] Q₀,
      ∃ Φ : Fin 3 → W →L[ℝ] E,
        (∀ w : W, (∀ v, (ψ (w v)).re = 0) → ∀ v : E,
          q₃ 0 (fun k => ∑ i : Fin 3, v i * Φ k w i) = ψ (w v)) ∧
        ∀ A₀ : E → W, ContDiff ℝ 1 A₀ → (∀ p v, (ψ (A₀ p v)).re = 0) →
        let a := fun p => ψ.comp (A₀ p)
        (∀ p v w, ψ (matrixFormCurvature A₀ p v w) =
          (fderiv ℝ a p v) w - (fderiv ℝ a p w) v + (a p v * a p w - a p w * a p v)) →
        ∀ x : V₃, (∀ k, ⇑(x k) =ᵐ[μ] jet (Φ k ∘ A₀)) →
        (∀ᵐ p ∂μ, ∀ i j : Fin 3,
          q₃ 0 (fun k => x k p i.succ j) = fderiv ℝ a p (e i) (e j)) ∧
        (∀ᵐ p ∂μ, (∀ v, field x p v = ψ (A₀ p v)) ∧
          ∀ i j, curv x p i j = ψ (matrixFormCurvature A₀ p (e i) (e j))) := by
  dsimp only
  intro ψ
  refine ⟨readComponents ψ, ?_, ?_⟩
  · intro w hreal v
    exact read_on_vector ψ w v (hreal v)
  · intro A₀ hA₀ hreal hcurvature x hx
    have hslots :
        ∀ᵐ p ∂((volume : Measure Space).restrict (Metric.ball (0 : Space) 1)),
          ∀ k, x k p 0 = readComponents ψ k (A₀ p) ∧
            ∀ i : Fin 3, x k p i.succ = fderiv ℝ (readComponents ψ k ∘ A₀) p (axis i) :=
      eventually_all.mpr fun k => jet_slots (x k) (readComponents ψ k ∘ A₀) (hx k)
    have hderiv :
        ∀ᵐ p ∂((volume : Measure Space).restrict (Metric.ball (0 : Space) 1)),
          ∀ i j : Fin 3, assembleImaginary (fun k => x k p i.succ j) =
            fderiv ℝ (fun y => ψ.comp (A₀ y)) p (axis i) (axis j) := by
      filter_upwards [hslots] with p hp i j
      have hslot (k : Fin 3) :
          x k p i.succ j = fderiv ℝ (readComponents ψ k ∘ A₀) p (axis i) j :=
        congrArg (fun w : Space => w j) ((hp k).2 i)
      simp only [hslot]
      exact read_axis_derivative ψ A₀ hA₀ hreal p (axis i) j
    refine ⟨hderiv, ?_⟩
    filter_upwards [hslots, hderiv] with p hp hdp
    have hvalue (k j : Fin 3) : x k p 0 j = readComponents ψ k (A₀ p) j :=
      congrArg (fun w : Space => w j) (hp k).1
    have hbasis (j : Fin 3) :
        assembleImaginary (fun k => x k p 0 j) = ψ (A₀ p (axis j)) := by
      simp only [hvalue]
      exact read_on_axis ψ (A₀ p) j (hreal p (axis j))
    constructor
    · intro v
      change assembleImaginary (fun k => ∑ i : Fin 3, v i * x k p 0 i) = _
      simp only [hvalue]
      exact read_on_vector ψ (A₀ p) v (hreal p v)
    · intro i j
      change
        assembleImaginary (fun k => x k p i.succ j) -
          assembleImaginary (fun k => x k p j.succ i) +
          (assembleImaginary (fun k => x k p 0 i) * assembleImaginary (fun k => x k p 0 j) -
            assembleImaginary (fun k => x k p 0 j) * assembleImaginary (fun k => x k p 0 i)) =
          ψ (matrixFormCurvature A₀ p (axis i) (axis j))
      rw [hdp i j, hdp j i, hbasis i, hbasis j]
      exact (hcurvature p (axis i) (axis j)).symm

end KnotHolonomy.ProofExecution20261113.ReadingRealComponentsOfThePhysicalConnectionGivesTheOrderedQuaternionCurvatureOfItsFirstJet


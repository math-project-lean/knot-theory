import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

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

namespace KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev ScalarField := Space → ℝ

private abbrev coordinate (i : Fin 3) : Space →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private abbrev coordinateMul (i : Fin 3) : ScalarField →ₗ[ℝ] ScalarField :=
  LinearMap.mul ℝ ScalarField (fun p : Space => p i)

private abbrev degreeSpace : ℕ → Submodule ℝ ScalarField :=
  Nat.rec (motive := fun _ => Submodule ℝ ScalarField)
    (Submodule.span ℝ ({1} : Set ScalarField))
    (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (coordinateMul i))

private abbrev coordinateDerivative (i : Fin 3) (f : ScalarField) : ScalarField :=
  fun p => fderiv ℝ f p (EuclideanSpace.single i (1 : ℝ))

private theorem degreeSpace_succ_le {n : ℕ} {S : Submodule ℝ ScalarField}
    (hOld : degreeSpace n ≤ S)
    (hCoordinate : ∀ i : Fin 3, ∀ f ∈ degreeSpace n, (coordinateMul i) f ∈ S) :
    degreeSpace (n + 1) ≤ S := by
  change degreeSpace n ⊔ (⨆ i : Fin 3, (degreeSpace n).map (coordinateMul i)) ≤ S
  refine sup_le hOld (iSup_le ?_)
  intro i g hg
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hg
  exact hCoordinate i f hf

private theorem degreeSpace_operations :
    (∀ n, (degreeSpace n).FG) ∧ Monotone degreeSpace ∧
    (∀ n c, (fun _ : Space => c) ∈ degreeSpace n) ∧
    (∀ n f, f ∈ degreeSpace n → ∀ i : Fin 3,
      (fun p : Space => p i * f p) ∈ degreeSpace (n + 1)) := by
  have hFinite (n : ℕ) : (degreeSpace n).FG := by
    induction n with
    | zero =>
        exact Submodule.fg_span_singleton (1 : ScalarField)
    | succ n ih =>
        change (degreeSpace n ⊔
          (⨆ i : Fin 3, (degreeSpace n).map (coordinateMul i))).FG
        refine ih.sup (Submodule.fg_iSup _ ?_)
        intro i
        exact ih.map (coordinateMul i)
  have hMono : Monotone degreeSpace := by
    refine monotone_nat_of_le_succ fun n => ?_
    change degreeSpace n ≤ degreeSpace n ⊔
      (⨆ i : Fin 3, (degreeSpace n).map (coordinateMul i))
    exact le_sup_left
  refine ⟨hFinite, hMono, ?_, ?_⟩
  · intro n c
    apply hMono (Nat.zero_le n)
    exact Submodule.mem_span_singleton.mpr ⟨c, by
      funext p
      change c * 1 = c
      exact mul_one c⟩
  · intro n f hf i
    have hMap : coordinateMul i f ∈ (degreeSpace n).map (coordinateMul i) :=
      Submodule.mem_map_of_mem hf
    have hInSum : coordinateMul i f ∈
        ⨆ j : Fin 3, (degreeSpace n).map (coordinateMul j) :=
      le_iSup (fun j : Fin 3 => (degreeSpace n).map (coordinateMul j)) i hMap
    change coordinateMul i f ∈ degreeSpace n ⊔
      (⨆ j : Fin 3, (degreeSpace n).map (coordinateMul j))
    exact (le_sup_right : (⨆ j : Fin 3, (degreeSpace n).map (coordinateMul j)) ≤
      degreeSpace n ⊔ (⨆ j : Fin 3, (degreeSpace n).map (coordinateMul j))) hInSum

private theorem degreeSpace_smooth (n : ℕ) (f : ScalarField)
    (hf : f ∈ degreeSpace n) : ContDiff ℝ ∞ f := by
  let smooth : Submodule ℝ ScalarField :=
    { carrier := {g | ContDiff ℝ ∞ g}
      zero_mem' := by
        change ContDiff ℝ ∞ (fun _ : Space => (0 : ℝ))
        exact contDiff_const
      add_mem' := by
        intro g h hg hh
        change ContDiff ℝ ∞ g at hg
        change ContDiff ℝ ∞ h at hh
        change ContDiff ℝ ∞ (fun p => g p + h p)
        exact hg.add hh
      smul_mem' := by
        intro c g hg
        change ContDiff ℝ ∞ g at hg
        change ContDiff ℝ ∞ (fun p => c • g p)
        exact hg.const_smul c }
  have hLe (k : ℕ) : degreeSpace k ≤ smooth := by
    induction k with
    | zero =>
        change Submodule.span ℝ ({1} : Set ScalarField) ≤ smooth
        apply (Submodule.span_singleton_le_iff_mem (1 : ScalarField) smooth).2
        change ContDiff ℝ ∞ (fun _ : Space => (1 : ℝ))
        exact contDiff_const
    | succ k ih =>
        refine degreeSpace_succ_le ih ?_
        intro i g hg
        have hgSmooth : ContDiff ℝ ∞ g := ih hg
        exact (coordinate i).contDiff.mul hgSmooth
  exact hLe n hf

private theorem degreeSpace_derivative (n : ℕ) (f : ScalarField)
    (hf : f ∈ degreeSpace n) (i : Fin 3) :
    coordinateDerivative i f ∈ degreeSpace (n - 1) := by
  obtain ⟨_, hMono, _, hCoordinate⟩ := degreeSpace_operations
  have hConstant (c : ℝ) : coordinateDerivative i (c • (1 : ScalarField)) = 0 := by
    have hField : c • (1 : ScalarField) = (fun _ : Space => c) := by
      funext p
      change c * 1 = c
      exact mul_one c
    rw [hField]
    funext p
    simp only [coordinateDerivative, fderiv_fun_const, Pi.zero_apply, zero_apply]
  induction n generalizing f with
  | zero =>
      change f ∈ Submodule.span ℝ ({1} : Set ScalarField) at hf
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
      rw [hConstant]
      exact (degreeSpace 0).zero_mem
  | succ n ih =>
      change coordinateDerivative i f ∈ degreeSpace n
      let eligible : Submodule ℝ ScalarField :=
        { carrier := {g | ContDiff ℝ ∞ g ∧ coordinateDerivative i g ∈ degreeSpace n}
          zero_mem' := by
            refine ⟨contDiff_const, ?_⟩
            have hZero : coordinateDerivative i (0 : ScalarField) = 0 := by
              funext p
              simp only [coordinateDerivative, fderiv_zero, Pi.zero_apply,
                zero_apply]
            rw [hZero]
            exact (degreeSpace n).zero_mem
          add_mem' := by
            rintro g h ⟨hgSmooth, hg⟩ ⟨hhSmooth, hh⟩
            refine ⟨hgSmooth.add hhSmooth, ?_⟩
            have hAdd : coordinateDerivative i (g + h) =
                coordinateDerivative i g + coordinateDerivative i h := by
              funext p
              change fderiv ℝ (g + h) p (EuclideanSpace.single i 1) = _
              rw [fderiv_add
                (hgSmooth.differentiable (by simp) p)
                (hhSmooth.differentiable (by simp) p)]
              rfl
            rw [hAdd]
            exact (degreeSpace n).add_mem hg hh
          smul_mem' := by
            rintro c g ⟨hgSmooth, hg⟩
            refine ⟨hgSmooth.const_smul c, ?_⟩
            have hSmul : coordinateDerivative i (c • g) =
                c • coordinateDerivative i g := by
              funext p
              change fderiv ℝ (c • g) p (EuclideanSpace.single i 1) = _
              rw [fderiv_const_smul (hgSmooth.differentiable (by simp) p) c]
              rfl
            rw [hSmul]
            exact (degreeSpace n).smul_mem c hg }
      have hOld : degreeSpace n ≤ eligible := by
        intro g hg
        exact ⟨degreeSpace_smooth n g hg, hMono (Nat.sub_le n 1) (ih g hg)⟩
      have hMul (j : Fin 3) (g : ScalarField) (hg : g ∈ degreeSpace n) :
          coordinateMul j g ∈ eligible := by
        have hSmooth := degreeSpace_smooth n g hg
        refine ⟨(coordinate j).contDiff.mul hSmooth, ?_⟩
        have hProduct :
            coordinateDerivative i (fun p : Space => p j * g p) =
              (fun p : Space => p j * coordinateDerivative i g p) +
                ((EuclideanSpace.single i (1 : ℝ) : Space) j) • g := by
          funext p
          have hProj : HasFDerivAt (fun q : Space => q j) (coordinate j) p :=
            (coordinate j).hasFDerivAt
          have hgAt := hSmooth.differentiable (by simp) p
          change fderiv ℝ ((fun q : Space => q j) * g) p (EuclideanSpace.single i 1) = _
          rw [(hProj.mul hgAt.hasFDerivAt).fderiv]
          change p j * coordinateDerivative i g p +
              g p * (EuclideanSpace.single i (1 : ℝ) : Space) j =
            p j * coordinateDerivative i g p +
              (EuclideanSpace.single i (1 : ℝ) : Space) j * g p
          rw [mul_comm (g p)]
        change coordinateDerivative i (fun p : Space => p j * g p) ∈ degreeSpace n
        rw [hProduct]
        have hLinearPart :
            (fun p : Space => p j * coordinateDerivative i g p) ∈ degreeSpace n := by
          cases n with
          | zero =>
              change g ∈ Submodule.span ℝ ({1} : Set ScalarField) at hg
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg
              rw [hConstant]
              simp only [Pi.zero_apply, mul_zero]
              change (0 : ScalarField) ∈ degreeSpace 0
              exact (degreeSpace 0).zero_mem
          | succ k =>
              exact hCoordinate k (coordinateDerivative i g) (ih g hg) j
        exact (degreeSpace n).add_mem hLinearPart
          ((degreeSpace n).smul_mem _ hg)
      exact (degreeSpace_succ_le hOld hMul hf).2

private theorem degreeSpace_contains_polynomial (f : MvPolynomial (Fin 3) ℝ) :
    ∃ n : ℕ, (fun p : Space => MvPolynomial.eval (fun i => p i) f) ∈ degreeSpace n := by
  obtain ⟨_, hMono, hConst, hCoordinate⟩ := degreeSpace_operations
  induction f using MvPolynomial.induction_on with
  | C c =>
      exact ⟨0, by simpa only [MvPolynomial.eval_C] using hConst 0 c⟩
  | add f g hf hg =>
      obtain ⟨m, hm⟩ := hf
      obtain ⟨n, hn⟩ := hg
      refine ⟨max m n, ?_⟩
      have hSum := (degreeSpace (max m n)).add_mem
        (hMono (le_max_left m n) hm) (hMono (le_max_right m n) hn)
      change (fun p : Space =>
        MvPolynomial.eval (fun i => p i) f + MvPolynomial.eval (fun i => p i) g) ∈
        degreeSpace (max m n) at hSum
      simpa only [MvPolynomial.eval_add] using hSum
  | mul_X f i hf =>
      obtain ⟨n, hn⟩ := hf
      exact ⟨n + 1, by
        simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X,
          mul_comm (MvPolynomial.eval _ f)] using
          hCoordinate n _ hn i⟩

theorem the_three_space_polynomial_filtration_contains_every_polynomial_and_lowers_degree_under_derivatives :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let P : ℕ → Submodule ℝ (E → ℝ) :=
      Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
        (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    ∀ m : ℕ, Submodule.FG (P m) ∧ Monotone P ∧
    (∀ c : ℝ, (fun _ : E => c) ∈ P m) ∧
    (∀ n f, f ∈ P n → ContDiff ℝ ∞ f) ∧
    (∀ n f, f ∈ P n → ∀ i : Fin 3, (fun x : E => x i * f x) ∈ P (n+1)) ∧
    (∀ n f, f ∈ P (n+1) → ∀ i, d i f ∈ P n) ∧
    (∀ f : MvPolynomial (Fin 3) ℝ,
      ∃ n : ℕ, (fun x : E => MvPolynomial.eval (fun i => x i) f) ∈ P n) := by
  dsimp only
  intro m
  obtain ⟨hFinite, hMono, hConst, hCoordinate⟩ := degreeSpace_operations
  refine ⟨hFinite m, hMono, hConst m, degreeSpace_smooth, hCoordinate, ?_,
    degreeSpace_contains_polynomial⟩
  intro n f hf i
  exact degreeSpace_derivative (n + 1) f hf i

end KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering

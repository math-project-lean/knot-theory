import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11TransverseDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11CartanAlternation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11BaseOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
open Set MeasureTheory
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open ContinuousAlternatingMap
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

abbrev TimeForms (k : ℕ) := ContinuousAlternatingMap ℝ (X × ℝ) ℂ (Fin k)
abbrev BaseForms (k : ℕ) := ContinuousAlternatingMap ℝ X ℂ (Fin k)

def restrictTime (k : ℕ) : TimeForms (X := X) k →L[ℝ] BaseForms (X := X) k :=
  compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ X ℝ)

def contractTime (k : ℕ) : TimeForms (X := X) (k+1) →L[ℝ] BaseForms (X := X) k :=
  (restrictTime (X := X) k).comp SC11.insertT

def prismK (k : ℕ) (A : X × ℝ → TimeForms (X := X) (k+1)) (x : X) : BaseForms (X := X) k :=
  ∫ t in (0 : ℝ)..1, contractTime k (A (x,t))

theorem prismK_smooth (k : ℕ) (A : X × ℝ → TimeForms (X := X) (k+1))
    (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (prismK k A) := by
  change ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, contractTime (X := X) k (A (x,t)))
  exact SC11.variable_interval_smooth (fun _ : X => (0 : ℝ)) (fun _ : X => (1 : ℝ))
    contDiff_const contDiff_const ((contractTime (X := X) k) ∘ A)
    ((contractTime (X := X) k).contDiff.comp hA)

theorem prismK_fderiv (k : ℕ) (A : X × ℝ → TimeForms (X := X) (k+1))
    (hA : ContDiff ℝ ∞ A) (x v : X) :
    (fderiv ℝ (prismK k A) x) v =
      ∫ t in (0 : ℝ)..1, contractTime k ((fderiv ℝ A (x,t)) (v,0)) := by
  let G := fun p : X × ℝ => contractTime k (A p)
  have hG : ContDiff ℝ ∞ G := by
    change ContDiff ℝ ∞ ((contractTime (X := X) k) ∘ A)
    exact (contractTime (X := X) k).contDiff.comp hA
  have hp : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hK : HasFDerivAt (prismK k A) (fderiv ℝ (prismK k A) x) (x + (0:ℝ) • v) := by
    simpa using ((prismK_smooth k A hA).differentiable (by simp) x).hasFDerivAt
  have h1 : HasDerivAt (fun r : ℝ => prismK k A (x + r • v))
      ((fderiv ℝ (prismK k A) x) v) 0 := HasFDerivAt.comp_hasDerivAt (l := prismK k A)
        (f := fun r : ℝ => x + r • v) 0 hK hp
  have h2 := SC11.horizontal_interval 0 1 G hG x v
  have he (t : ℝ) : SC11.dx G v (x,t) = contractTime k ((fderiv ℝ A (x,t)) (v,0)) := by
    have h := (contractTime k).hasFDerivAt.comp (x,t) ((hA.differentiable (by simp) (x,t)).hasFDerivAt)
    unfold SC11.dx
    rw [show fderiv ℝ G (x,t) = (contractTime k).comp (fderiv ℝ A (x,t)) from h.fderiv]
    rfl
  exact h1.unique (by simpa only [he,prismK,G] using h2)

#print axioms prismK_fderiv
#print axioms prismK_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07

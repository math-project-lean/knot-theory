import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02
noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9800

section Deriv
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d q : ℕ}
def firstProduct (c : NativeE d →L[ℝ] ℝ) (a : NativeOrdered d q V) :
    NativeOrdered d (q+1) V :=
  (c.smulRight a).uncurryLeft

theorem firstProduct_apply (c : NativeE d →L[ℝ] ℝ) (a : NativeOrdered d q V)
    (u : Fin (q+1) → NativeE d) :
    firstProduct c a u = c (u 0) • a (fun k => u k.succ) := rfl

theorem firstProduct_smul (c : NativeE d →L[ℝ] ℝ) (a : NativeOrdered d q V) (w : ℝ) :
    firstProduct c (w • a) = w • firstProduct c a := by
  apply ContinuousMultilinearMap.ext
  intro u
  exact smul_comm (c (u 0)) w (a (fun k => u k.succ))

theorem first_derivative {f : NativeE d → ℝ} {T : NativeE d → NativeOrdered d q V}
    {x : NativeE d} (hf : DifferentiableAt ℝ f x) (hT : DifferentiableAt ℝ T x) :
    orderedDerivativeTensor (fun y => f y • T y) x =
      orderedDerivativeTensor (fun y => f x • T y) x +
      firstProduct (fderiv ℝ f x) (T x) := by
  have hd := (hf.hasFDerivAt.smul hT.hasFDerivAt).fderiv
  have hc := (hT.hasFDerivAt.const_smul (f x)).fderiv
  unfold orderedDerivativeTensor
  change fderiv ℝ (fun y => f y • T y) x =
    f x • fderiv ℝ T x + (fderiv ℝ f x).smulRight (T x) at hd
  change fderiv ℝ (fun y => f x • T y) x = f x • fderiv ℝ T x at hc
  rw [hd,hc]
  apply ContinuousMultilinearMap.ext
  intro u
  rfl
end Deriv

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (C : LocalConnectionCoefficients A V) {q : ℕ} (i : A.Chart)
  {x : A.Model} {f : A.Model → ℝ} {T : A.Model → NativeOrdered A.dimension q (V i)}

theorem covariant_product (hf : DifferentiableAt ℝ f x) (hT : DifferentiableAt ℝ T x) :
    orderedCovariantTensor C i (fun y => f y • T y) x =
      f x • orderedCovariantTensor C i T x + firstProduct (fderiv ℝ f x) (T x) := by
  rw [← orderedCovariantTensor_smul C i T x hT (f x)]
  unfold orderedCovariantTensor
  rw [first_derivative hf hT]
  dsimp only
  abel

theorem covariant_germ (hf : DifferentiableAt ℝ f x) (hT : DifferentiableAt ℝ T x)
    (U : A.Model → NativeOrdered A.dimension q (V i))
    (he : U =ᶠ[𝓝 x] fun y => f y • T y) :
    orderedCovariantTensor C i U x =
      f x • orderedCovariantTensor C i T x + firstProduct (fderiv ℝ f x) (T x) := by
  refine Eq.trans ?_ (covariant_product C i hf hT)
  unfold orderedCovariantTensor orderedDerivativeTensor
  rw [he.fderiv_eq,he.eq_of_nhds]

theorem weighted_covariant_gap (hf : DifferentiableAt ℝ f x) (hT : DifferentiableAt ℝ T x)
    (U : A.Model → NativeOrdered A.dimension q (V i))
    (he : U =ᶠ[𝓝 x] fun y => f y • T y)
    (w : ℝ) (hw : 0 < w) (a : NativeOrdered A.dimension q (V i)) (ha : T x = w • a) :
    w⁻¹ • orderedCovariantTensor C i U x -
      f x • w⁻¹ • orderedCovariantTensor C i T x = firstProduct (fderiv ℝ f x) a := by
  rw [covariant_germ C i hf hT U he, ha, firstProduct_smul, smul_add,inv_smul_smul₀ hw.ne',
    smul_comm w⁻¹ (f x), add_sub_cancel_left]

#print axioms firstProduct_apply
#print axioms firstProduct_smul
#print axioms first_derivative
#print axioms covariant_product
#print axioms covariant_germ
#print axioms weighted_covariant_gap
end Knot036.Cutoff
end

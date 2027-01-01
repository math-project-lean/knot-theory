import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeCoreRegularity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! The original SmoothTensor predicate supplies genuine section regularity
also for arbitrary smooth vector fields, by expansion in the same native
tangent trivialization. This is used for native connection/curvature formulas;
the bundle, tensor, local extensions and vector fields are retained literally. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Every actual tangent vector near q expands in the native extensions of
the actual native frame at q, with its genuine trivialization coefficients. -/
theorem vector_eq_native_extension_sum (q x : M)
    (hx : x ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet)
    (v : TangentSpace (𝓡 n) x) :
    v = ∑ i : Fin n,
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) q ⟨x, v⟩).2 i •
        FiberBundle.extend (Model n) (tangentFrame q i) x := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  let w : Model n := (e ⟨x, v⟩).2
  have hcoord (i : Fin n) : (e ⟨q, tangentFrame q i⟩).2 =
      EuclideanSpace.basisFun (Fin n) ℝ i := by
    change (tangentCoordinates q)
      ((tangentCoordinates q).symm (EuclideanSpace.basisFun (Fin n) ℝ i)) = _
    exact (tangentCoordinates q).apply_symm_apply _
  have hext (i : Fin n) : FiberBundle.extend (Model n) (tangentFrame q i) x =
      e.symmL ℝ x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    change e.symm x ((e ⟨q, tangentFrame q i⟩).2) = _
    rw [hcoord, e.symmL_apply (R := ℝ) hx]
  have hw : (∑ i : Fin n, w i • EuclideanSpace.basisFun (Fin n) ℝ i) = w := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
  symm
  calc
    _ = e.symmL ℝ x (∑ i : Fin n, w i • EuclideanSpace.basisFun (Fin n) ℝ i) := by
      simp only [map_sum, map_smul, hext] <;> rfl
    _ = e.symmL ℝ x w := congrArg (e.symmL ℝ x) hw
    _ = v := by
      rw [e.symmL_apply (R := ℝ) hx]
      exact (e.continuousLinearEquivAt ℝ x hx).symm_apply_apply v

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- Multilinearity gives the exact finite expansion in the same tensor fiber. -/
theorem tensor_contraction_eq_native_extension_sum {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (q : M)
    (X : Fin p → VectorField (n := n) (M := M)) (x : M)
    (hx : x ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet) :
    a x (fun j => X j x) =
      ∑ index : Fin p → Fin n,
        (∏ j : Fin p,
          (trivializationAt (Model n) (TangentSpace (𝓡 n)) q ⟨x, X j x⟩).2 (index j)) •
        a x (fun j => FiberBundle.extend (Model n) (tangentFrame q (index j)) x) := by
  classical
  have hfields : (fun j : Fin p => X j x) =
      (fun j => ∑ i : Fin n,
        (trivializationAt (Model n) (TangentSpace (𝓡 n)) q ⟨x, X j x⟩).2 i •
          FiberBundle.extend (Model n) (tangentFrame q i) x) := by
    funext j
    exact vector_eq_native_extension_sum q x hx (X j x)
  rw [hfields, ContinuousMultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro index hi
  exact (a x).map_smul_univ _ _

/-- Contracting any original smooth tensor with actual vector fields smooth
at q gives a genuine bundle section smooth at q. -/
theorem smoothTensor_contraction_contMDiffAt {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (q : M)
    (X : Fin p → VectorField (n := n) (M := M))
    (hX : ∀ j : Fin p,
      ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
        (fun x => (⟨x, X j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, a x (fun j => X j x)⟩ : TotalSpace F V)) q := by
  classical
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  have hc (j : Fin p) : ContMDiffAt (𝓡 n) 𝓘(ℝ, Model n) ∞
      (fun x => (e ⟨x, X j x⟩).2) q :=
    (Bundle.contMDiffAt_section (IB := 𝓡 n) q).mp (hX j)
  have hci (j : Fin p) (i : Fin n) : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => (e ⟨x, X j x⟩).2 i) q := by
    simpa only [Function.comp_def, innerSL_apply_apply, EuclideanSpace.basisFun_inner] using
      (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).contMDiffAt.comp q (hc j)
  have hsum : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, ∑ index : Fin p → Fin n,
        (∏ j : Fin p, (e ⟨x, X j x⟩).2 (index j)) •
          a x (fun j => FiberBundle.extend (Model n) (tangentFrame q (index j)) x)⟩ :
        TotalSpace F V)) q := by
    apply ContMDiffAt.sum_section
    intro index hi
    apply ContMDiffAt.smul_section
    · exact ContMDiffAt.prod (fun j hj => hci j (index j))
    · exact smoothTensor_nativeExtension_contMDiffAt F a ha q
        (fun j => tangentFrame q (index j))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) q)] with x hx
  exact congrArg (fun w : V x => (⟨x, w⟩ : TotalSpace F V))
    (tensor_contraction_eq_native_extension_sum a q X x hx)

/-- Global genuine smoothness for the original contractions. -/
theorem smoothTensor_contraction_contMDiff {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (X : Fin p → VectorField (n := n) (M := M))
    (hX : ∀ j : Fin p,
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
        (fun x => (⟨x, X j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, a x (fun j => X j x)⟩ : TotalSpace F V)) := by
  intro q
  exact smoothTensor_contraction_contMDiffAt F a ha q X (fun j => hX j q)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

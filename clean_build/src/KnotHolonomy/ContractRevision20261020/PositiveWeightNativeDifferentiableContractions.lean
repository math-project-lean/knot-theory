import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeContractions

/-! Differentiable tangent fields suffice in the exact tensor contraction.
This is the regularity required by native TensorialAt, whose hypotheses are
MDifferentiableAt rather than C-infinity vector fields. -/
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
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- Original SmoothTensor coefficients and locally differentiable actual
vector fields imply precisely the native section differentiability. -/
theorem smoothTensor_contraction_mdifferentiableAt {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (q : M)
    (X : Fin p → VectorField (n := n) (M := M))
    (hX : ∀ j : Fin p,
      MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
        (fun x => (⟨x, X j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
      (fun x => (⟨x, a x (fun j => X j x)⟩ : TotalSpace F V)) q := by
  classical
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  have hc (j : Fin p) : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Model n)
      (fun x => (e ⟨x, X j x⟩).2) q :=
    (mdifferentiableAt_section (𝓡 n) (X j)).mp (hX j)
  have hci (j : Fin p) (i : Fin n) : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ)
      (fun x => (e ⟨x, X j x⟩).2 i) q := by
    simpa only [Function.comp_def, innerSL_apply_apply, EuclideanSpace.basisFun_inner] using
      (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).differentiable.comp_mdifferentiableAt (hc j)
  have hsum : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
      (fun x => (⟨x, ∑ index : Fin p → Fin n,
        (∏ j : Fin p, (e ⟨x, X j x⟩).2 (index j)) •
          a x (fun j => FiberBundle.extend (Model n) (tangentFrame q (index j)) x)⟩ :
        TotalSpace F V)) q := by
    apply MDifferentiableAt.sum_section
    intro index hi
    apply MDifferentiableAt.smul_section
    · have hprod : (fun x => ∏ j : Fin p, (e ⟨x, X j x⟩).2 (index j)) =
          (∏ j : Fin p, fun x => (e ⟨x, X j x⟩).2 (index j)) := by
        funext x
        simp only [Finset.prod_apply]
      rw [hprod]
      exact MDifferentiableAt.prod (t := Finset.univ) (fun j hj => hci j (index j))
    · exact smoothTensor_nativeExtension_mdifferentiableAt F a ha q
        (fun j => tangentFrame q (index j))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) q)] with x hx
  exact congrArg (fun w : V x => (⟨x, w⟩ : TotalSpace F V))
    (tensor_contraction_eq_native_extension_sum a q X x hx)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

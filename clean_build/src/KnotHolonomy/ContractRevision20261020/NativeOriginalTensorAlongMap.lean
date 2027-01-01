import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeContractions

/-! The original chart definition of SmoothTensor supplies smooth evaluation
along genuine smooth maps and genuine tangent vectors over those maps.  The
tensor, its values and every vector are retained literally.  This permits
actual end slices to be put into the native smooth-form carrier. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- Exact finite expansion for arbitrary tangent vectors over one point.
The old and new expressions use the same tensor and the same physical
fiber; the native extensions only give a local calculation. -/
theorem tensor_value_eq_native_extension_sum {r : ℕ}
    (a : Tensor (n := n) (V := V) r) (q y : M)
    (hy : y ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet)
    (X : Fin r → TangentSpace (𝓡 n) y) :
    a y X = ∑ index : Fin r → Fin n,
      (∏ j : Fin r,
        (trivializationAt (Model n) (TangentSpace (𝓡 n)) q ⟨y,X j⟩).2 (index j)) •
      a y (fun j => FiberBundle.extend (Model n) (tangentFrame q (index j)) y) := by
  classical
  have hX : X = fun j => ∑ i : Fin n,
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) q ⟨y,X j⟩).2 i •
        FiberBundle.extend (Model n) (tangentFrame q i) y := by
    funext j
    exact vector_eq_native_extension_sum q y hy (X j)
  conv_lhs => rw [hX]
  rw [ContinuousMultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro index hi
  exact (a y).map_smul_univ _ _

/-- Genuine smoothness of the actual tensor evaluated on smooth vectors
along a smooth map.  No pullback regularity is assumed separately. -/
theorem smoothTensor_along_contMDiffAt {r : ℕ}
    (a : Tensor (n := n) (V := V) r) (ha : SmoothTensor F a)
    (f : N → M) (x₀ : N) (hf : ContMDiffAt I (𝓡 n) ∞ f x₀)
    (X : Fin r → (x : N) → TangentSpace (𝓡 n) (f x))
    (hX : ∀ j, ContMDiffAt I (𝓡 n).tangent ∞
      (fun x => (⟨f x,X j x⟩ : TangentBundle (𝓡 n) M)) x₀) :
    ContMDiffAt I ((𝓡 n).prod 𝓘(ℝ,F)) ∞
      (fun x => (⟨f x,a (f x) (fun j => X j x)⟩ : TotalSpace F V)) x₀ := by
  classical
  let q := f x₀
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  let eV := trivializationAt F V q
  have hc (j : Fin r) : ContMDiffAt I 𝓘(ℝ,Model n) ∞
      (fun x => (e ⟨f x,X j x⟩).2) x₀ :=
    (Bundle.contMDiffAt_totalSpace.mp (hX j)).2
  have hci (j : Fin r) (i : Fin n) : ContMDiffAt I 𝓘(ℝ,ℝ) ∞
      (fun x => (e ⟨f x,X j x⟩).2 i) x₀ := by
    simpa only [Function.comp_def,innerSL_apply_apply,EuclideanSpace.basisFun_inner] using
      (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).contMDiffAt.comp x₀ (hc j)
  have haindex (index : Fin r → Fin n) : ContMDiffAt I 𝓘(ℝ,F) ∞
      (fun x => (eV ⟨f x,a (f x)
        (fun j => FiberBundle.extend (Model n) (tangentFrame q (index j)) (f x))⟩).2) x₀ := by
    exact ((Bundle.contMDiffAt_section (IB := 𝓡 n) q).mp
      (smoothTensor_nativeExtension_contMDiffAt F a ha q
        (fun j => tangentFrame q (index j)))).comp x₀ hf
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hf,?_⟩
  have hsum : ContMDiffAt I 𝓘(ℝ,F) ∞
      (fun x => ∑ index : Fin r → Fin n,
        (∏ j : Fin r, (e ⟨f x,X j x⟩).2 (index j)) •
        (eV ⟨f x,a (f x)
          (fun j => FiberBundle.extend (Model n) (tangentFrame q (index j)) (f x))⟩).2) x₀ := by
    apply ContMDiffAt.sum
    intro index hi
    exact (ContMDiffAt.prod (fun j hj => hci j (index j))).smul (haindex index)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) q)),
    hf.continuousAt (eV.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V q))]
    with x hx hxV
  let L : V (f x) →L[ℝ] F := eV.continuousLinearMapAt ℝ (f x)
  have hL (v : V (f x)) : L v = (eV ⟨f x,v⟩).2 :=
    eV.continuousLinearMapAt_apply_of_mem ℝ hxV v
  change (eV ⟨f x,a (f x) (fun j => X j x)⟩).2 = _
  rw [← hL,tensor_value_eq_native_extension_sum a q (f x) hx]
  simp only [map_sum,map_smul]
  simp only [hL,e]

/-- Global smoothness on the actual source follows pointwise from the
original SmoothTensor predicate and the actual source tangent maps. -/
theorem smoothTensor_along_contMDiff {r : ℕ}
    (a : Tensor (n := n) (V := V) r) (ha : SmoothTensor F a)
    (f : N → M) (hf : ContMDiff I (𝓡 n) ∞ f)
    (X : Fin r → (x : N) → TangentSpace (𝓡 n) (f x))
    (hX : ∀ j, ContMDiff I (𝓡 n).tangent ∞
      (fun x => (⟨f x,X j x⟩ : TangentBundle (𝓡 n) M))) :
    ContMDiff I ((𝓡 n).prod 𝓘(ℝ,F)) ∞
      (fun x => (⟨f x,a (f x) (fun j => X j x)⟩ : TotalSpace F V)) := by
  intro x
  exact smoothTensor_along_contMDiffAt F a ha f x (hf x) X (fun j => hX j x)

#print axioms smoothTensor_along_contMDiff

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07AdaptedNativeProduct
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC02 GC03
variable {m : ℕ} {E H M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace B] [ChartedSpace (Coord m) B] [IsManifold 𝓘(ℝ,Coord m) ∞ B]
local notation "J" => 𝓘(ℝ,Coord m)
local notation "Jp" => ModelWithCorners.prod (𝓘(ℝ,Coord m)) 𝓘(ℝ,ℝ)
local notation "V" => Coord (m+1)
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace B] [T2Space B] [CompactSpace M] [T2Space M]
theorem native_geodesic_signed_height (C : SignedProductCollarData (M:=M) (B:=B) I J) (b : B)
    (G : FibreTensor (M:=M) I) (sm : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (hB : FibreTensor (M:=B) J)
    (prod : ∀ p ∈ C.toProduct.source, G p = genericSignedCollarProductPullback I J C.toProduct hB p)
    (c : ℝ → M) (cg : NativeGeo (m:=m+1) I G c)
    (fit : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ C.toProduct.source ∧ (C.toProduct (c t)).1 ∈ (chartAt (Coord m) b).source) :
    ∀ t ∈ Icc (0:ℝ) 1, (C.toProduct (c t)).2 =
      (1-t)*(C.toProduct (c 0)).2 + t*(C.toProduct (c 1)).2 := by
  let e := signedAdaptedChart I C b
  let g := nativeChartMatrix I G e.chart
  let U := e.chart.target
  let A := adaptedBaseForm hB b
  have pEq (q : V) (hq : q ∈ U) : g q = productCoefficients A q := adapted_native_product I C b G hB prod q hq
  have coeff (q : V) (hq : q ∈ U) :
      (∀ᶠ x in 𝓝 q, ∀ j, g x 0 j = (1 : GC04.Mat (m+1)) 0 j) ∧
      (∀ᶠ t : ℝ in 𝓝 0, g (q + t • axisVector 0) = g q) ∧
      (∀ i j, DifferentiableAt ℝ (fun x => g x i j) q) ∧ (g q).det ≠ 0 := by
    refine ⟨?_,?_,fun i j => (native_matrix_smooth I G sm e.chart e.inverse q hq i j).differentiableAt (by simp),
      (native_matrix_positive I G sym pos e.chart e.inverse e.smooth q hq).det_pos.ne'⟩
    · filter_upwards [e.chart.open_target.mem_nhds hq] with x hx
      rw [pEq x hx]; exact (productCoefficients_normal A x).1
    · have cont : ContinuousAt (fun t : ℝ => q + t • axisVector (0 : Fin (m+1))) 0 := by fun_prop
      have mem : U ∈ 𝓝 (q + (0:ℝ) • axisVector (0 : Fin (m+1))) := by simpa using e.chart.open_target.mem_nhds hq
      filter_upwards [cont.preimage_mem_nhds mem] with t ht
      rw [pEq _ ht,pEq _ hq]
      exact (productCoefficients_normal A q).2 t
  have map : MapsTo c (Icc 0 1) e.chart.source := fun t ht => ⟨⟨(fit t ht).1,(fit t ht).2,mem_univ _⟩,mem_univ _⟩
  obtain ⟨Y,H⟩ := cg e map
  have yloc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (Y t).1 ∈ U := (H t ht).1.symm ▸ e.chart.map_source (map ht)
  have aff := (affine_collar_geodesic g 0 U coeff Y (fun t ht => ⟨yloc t ht,(H t ht).2⟩)).1
  have height (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (Y t).1 0 = (C.toProduct (c t)).2 := by
    rw [(H t ht).1]
    exact congrArg Prod.snd ((coordinateSplit m).apply_symm_apply
      ((chartAt (Coord m) b (C.toProduct (c t)).1), (C.toProduct (c t)).2))
  intro t ht
  simpa only [height t ht,height 0 (by norm_num),height 1 (by norm_num)] using aff t ht
#print axioms native_geodesic_signed_height
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07

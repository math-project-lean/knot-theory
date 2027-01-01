import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeFrames

/-! Original chart-coefficient smoothness supplies the precise native section
regularity needed by the connection's Leibniz rule. The proof expands the
ORIGINAL tangent extensions in the ORIGINAL coordinate frame. No regularity
of the target derivative, completion or operator is added as input. -/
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

/-- Native-extension contractions have a finite expansion with the original
tensor coefficients and constant real coefficients. -/
theorem nativeExtension_coordinate_expansion {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (q : M)
    (v : Fin p → TangentSpace (𝓡 n) q) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target)
    (hb : (extChartAt (𝓡 n) q).symm z ∈ (trivializationAt F V q).baseSet) :
    (trivializationAt F V q
      ⟨(extChartAt (𝓡 n) q).symm z,
        a ((extChartAt (𝓡 n) q).symm z)
          (fun j => FiberBundle.extend (Model n) (v j)
            ((extChartAt (𝓡 n) q).symm z))⟩).2 =
      ∑ index : Fin p → Fin n,
        (∏ j : Fin p,
          (trivializationAt (Model n) (TangentSpace (𝓡 n)) q ⟨q, v j⟩).2 (index j)) •
        (trivializationAt F V q
          ⟨(extChartAt (𝓡 n) q).symm z,
            a ((extChartAt (𝓡 n) q).symm z)
              (fun j => chartFrame q z (index j))⟩).2 := by
  classical
  let y := (extChartAt (𝓡 n) q).symm z
  let L : V y →L[ℝ] F := (trivializationAt F V q).continuousLinearMapAt ℝ y
  have hL (w : V y) : L w = (trivializationAt F V q ⟨y, w⟩).2 :=
    (trivializationAt F V q).continuousLinearMapAt_apply_of_mem ℝ hb w
  have hext : (fun j : Fin p => FiberBundle.extend (Model n) (v j) y) =
      (fun j => ∑ i : Fin n,
        (trivializationAt (Model n) (TangentSpace (𝓡 n)) q ⟨q, v j⟩).2 i •
          chartFrame q z i) := by
    funext j
    exact native_extend_eq_sum_chartFrame q (v j) z hz
  rw [← hL, hext, ContinuousMultilinearMap.map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro index hi
  rw [ContinuousMultilinearMap.map_smul_univ, map_smul, hL]

/-- Original SmoothTensor regularity is preserved when evaluating against
all the original fixed native extensions in one chart. -/
theorem smoothTensor_nativeExtension_coordinate_contDiffOn {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (q : M)
    (v : Fin p → TangentSpace (𝓡 n) q) :
    ContDiffOn ℝ ∞
      (fun z : Model n => (trivializationAt F V q
        ⟨(extChartAt (𝓡 n) q).symm z,
          a ((extChartAt (𝓡 n) q).symm z)
            (fun j => FiberBundle.extend (Model n) (v j)
              ((extChartAt (𝓡 n) q).symm z))⟩).2)
      ((extChartAt (𝓡 n) q).target ∩
        (extChartAt (𝓡 n) q).symm ⁻¹' (trivializationAt F V q).baseSet) := by
  classical
  have hsum : ContDiffOn ℝ ∞
      (fun z : Model n => ∑ index : Fin p → Fin n,
        (∏ j : Fin p,
          (trivializationAt (Model n) (TangentSpace (𝓡 n)) q ⟨q, v j⟩).2 (index j)) •
        (trivializationAt F V q
          ⟨(extChartAt (𝓡 n) q).symm z,
            a ((extChartAt (𝓡 n) q).symm z)
              (fun j => chartFrame q z (index j))⟩).2)
      ((extChartAt (𝓡 n) q).target ∩
        (extChartAt (𝓡 n) q).symm ⁻¹' (trivializationAt F V q).baseSet) := by
    apply ContDiffOn.sum
    intro index hi
    exact contDiffOn_const.smul (ha q index)
  apply hsum.congr
  intro z hz
  exact nativeExtension_coordinate_expansion F a q v z hz.1 hz.2

/-- The same native contraction is genuinely smooth as a section at its
basepoint, using only the original tensor's SmoothTensor predicate. -/
theorem smoothTensor_nativeExtension_contMDiffAt {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (q : M)
    (v : Fin p → TangentSpace (𝓡 n) q) :
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, a x (fun j => FiberBundle.extend (Model n) (v j) x)⟩ :
        TotalSpace F V)) q := by
  rw [Bundle.contMDiffAt_section]
  have hbase : (extChartAt (𝓡 n) q).symm ⁻¹' (trivializationAt F V q).baseSet ∈
      𝓝 ((extChartAt (𝓡 n) q) q) := by
    apply continuousAt_extChartAt_symm q
    simpa only [extChartAt_to_inv] using
      (trivializationAt F V q).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt F V q)
  have hc := (smoothTensor_nativeExtension_coordinate_contDiffOn F a ha q v).contDiffAt
    (Filter.inter_mem (extChartAt_target_mem_nhds q) hbase)
  have h := hc.contMDiffAt.comp q (contMDiffAt_extChartAt (I := 𝓡 n) (n := ∞))
  apply h.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) q] with x hx
  exact congrArg
    (fun t : M => (trivializationAt F V q
      ⟨t, a t (fun j => FiberBundle.extend (Model n) (v j) t)⟩).2)
    ((extChartAt (𝓡 n) q).left_inv hx).symm

/-- This discharges the exact local hypothesis of the native connection's
Leibniz rule for every original smooth core tensor. -/
theorem smoothTensor_nativeExtension_mdifferentiableAt {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (q : M)
    (v : Fin p → TangentSpace (𝓡 n) q) :
    MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
      (fun x => (⟨x, a x (fun j => FiberBundle.extend (Model n) (v j) x)⟩ :
        TotalSpace F V)) q := by
  exact (smoothTensor_nativeExtension_contMDiffAt F a ha q v).mdifferentiableAt (by simp)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

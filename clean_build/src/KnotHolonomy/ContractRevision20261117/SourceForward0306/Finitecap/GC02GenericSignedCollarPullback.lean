import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02CollarTensorBlend
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ParametrizedFiniteTensorEval
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02

variable {E H M F K B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [TopologicalSpace B] [ChartedSpace K B]
  [IsManifold J ∞ B] [CompactSpace B] [T2Space B]

/- The differential is taken in the supplied manifold atlases. -/
def genericSignedCollarTangentProduct (Φ : OpenPartialHomeomorph M (B × ℝ)) (q : M) :
    TangentSpace I q →L[ℝ] (TangentSpace J (Φ q).1 × ℝ) :=
  (mfderiv I J (fun p => (Φ p).1) q).prod
    (mfderiv I 𝓘(ℝ, ℝ) (fun p => (Φ p).2) q)

theorem genericSignedCollarTangentProduct_injective
    (Φ : OpenPartialHomeomorph M (B × ℝ))
    (hf : ContMDiffOn I (J.prod 𝓘(ℝ,ℝ)) ∞ Φ Φ.source)
    (hi : ContMDiffOn (J.prod 𝓘(ℝ,ℝ)) I ∞ Φ.symm Φ.target)
    (q : M) (hq : q ∈ Φ.source) :
    Function.Injective (genericSignedCollarTangentProduct I J Φ q) := by
  have Hf := ((hf.contMDiffAt (Φ.open_source.mem_nhds hq)).mdifferentiableAt (by simp))
  have Hi := ((hi.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hq))).mdifferentiableAt (by simp))
  have H₁ : MDifferentiableAt I J (fun p => (Φ p).1) q :=
    (contMDiff_fst.comp_contMDiffOn hf).mdifferentiableOn (by simp) q hq |>.mdifferentiableAt (Φ.open_source.mem_nhds hq)
  have H₂ : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun p => (Φ p).2) q :=
    (contMDiff_snd.comp_contMDiffOn hf).mdifferentiableOn (by simp) q hq |>.mdifferentiableAt (Φ.open_source.mem_nhds hq)
  have hp : mfderiv I (J.prod 𝓘(ℝ,ℝ)) Φ q = genericSignedCollarTangentProduct I J Φ q := by
    exact (H₁.hasMFDerivAt.prodMk H₂.hasMFDerivAt).mfderiv
  have Hcomp := mfderiv_comp q Hi Hf
  have hlocal : ((Φ.symm : B × ℝ → M) ∘ Φ) =ᶠ[𝓝 q] (id : M → M) :=
    Φ.eventually_left_inverse hq
  rw [hlocal.mfderiv_eq, mfderiv_id, hp] at Hcomp
  intro u v huv
  have h := congrArg (fun L => L u) Hcomp
  have h' := congrArg (fun L => L v) Hcomp
  exact h.trans ((congrArg (mfderiv (J.prod 𝓘(ℝ,ℝ)) I (Φ.symm : B × ℝ → M) (Φ q)) huv).trans h'.symm)

def genericSignedCollarProductPullback
    (Φ : OpenPartialHomeomorph M (B × ℝ)) (hB : FibreTensor (M := B) J)
    (q : M) : TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ :=
  let L := mfderiv I J (fun p => (Φ p).1) q
  let T := mfderiv I 𝓘(ℝ,ℝ) (fun p => (Φ p).2) q
  (L.precomp ℝ).comp ((hB (Φ q).1).comp L) +
    (T.precomp ℝ).comp ((ContinuousLinearMap.mul ℝ ℝ).comp T)

theorem genericSignedCollarProductPullback_apply
    (Φ : OpenPartialHomeomorph M (B × ℝ)) (hB : FibreTensor (M := B) J)
    (q : M) (u v : TangentSpace I q) :
    genericSignedCollarProductPullback I J Φ hB q u v =
      hB (Φ q).1 (genericSignedCollarTangentProduct I J Φ q u).1 (genericSignedCollarTangentProduct I J Φ q v).1 +
        (genericSignedCollarTangentProduct I J Φ q u).2 * (genericSignedCollarTangentProduct I J Φ q v).2 := by
  rfl

theorem genericSignedCollarProductPullback_pos
    (Φ : OpenPartialHomeomorph M (B × ℝ))
    (hf : ContMDiffOn I (J.prod 𝓘(ℝ,ℝ)) ∞ Φ Φ.source)
    (hi : ContMDiffOn (J.prod 𝓘(ℝ,ℝ)) I ∞ Φ.symm Φ.target)
    (hB : FibreTensor (M := B) J)
    (hpos : ∀ b w, w ≠ 0 → 0 < hB b w w)
    (q : M) (hq : q ∈ Φ.source) (v : TangentSpace I q) (hv : v ≠ 0) :
    0 < genericSignedCollarProductPullback I J Φ hB q v v := by
  rw [genericSignedCollarProductPullback_apply]
  let L := genericSignedCollarTangentProduct I J Φ q
  change 0 < hB (Φ q).1 (L v).1 (L v).1 + (L v).2 * (L v).2
  by_cases h : (L v).1 = 0
  · have h₂ : (L v).2 ≠ 0 := by
      intro h₂
      apply hv
      apply genericSignedCollarTangentProduct_injective I J Φ hf hi q hq
      rw [map_zero]
      exact Prod.ext h h₂
    simpa [h] using (mul_self_pos.mpr h₂)
  · exact add_pos_of_pos_of_nonneg (hpos _ _ h) (mul_self_nonneg _)

private theorem chartConstSmooth_generic (a q : M) (hq : q ∈ (chartAt H a).source)
    (u : E) :
    ContMDiffAt I I.tangent ∞ (fun p => (TotalSpace.mk' E p
      ((trivializationAt E (TangentSpace I) a).symmL ℝ p u) :
      TangentBundle I M)) q := by
  let τ := trivializationAt E (TangentSpace I) a
  have hb : q ∈ τ.baseSet := by simpa only [τ,TangentBundle.trivializationAt_baseSet] using hq
  have he := ((τ.contMDiffOn_symm (IB := I) (n := ∞)).contMDiffAt
    (τ.open_target.mem_nhds (τ.mem_target.mpr hb))).comp q
    (contMDiffAt_id.prodMk (contMDiffAt_const (c := u)))
  apply he.congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hb] with p hp
  rw [τ.symmL_apply hp]
  exact τ.mk_symm hp u

private theorem mfderiv_along_constFrame {F_t K_t N_t : Type*}
    [NormedAddCommGroup F_t] [NormedSpace ℝ F_t] [TopologicalSpace K_t]
    (J_t : ModelWithCorners ℝ F_t K_t) [TopologicalSpace N_t] [ChartedSpace K_t N_t] [IsManifold J_t ∞ N_t]
    (f : M → N_t) (U : Set M) (hU : IsOpen U) (hf : ContMDiffOn I J_t ∞ f U)
    (a q : M) (hq : q ∈ U) (ha : q ∈ (chartAt H a).source) (u : E) :
    ContMDiffAt I J_t.tangent ∞ (fun p => (TotalSpace.mk' F_t (f p)
      (mfderiv I J_t f p ((trivializationAt E
        (TangentSpace I) a).symmL ℝ p u)) : TangentBundle J_t N_t)) q := by
  let X := fun p => (TotalSpace.mk' E p
    ((trivializationAt E (TangentSpace I) a).symmL ℝ p u) :
      TangentBundle I M)
  have ht := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hT : ContMDiffOn I.tangent J_t.tangent ∞ (tangentMap I J_t f)
      (Bundle.TotalSpace.proj ⁻¹' U) := by
    apply ht.congr
    intro p hp
    unfold tangentMap tangentMapWithin
    rw [mfderivWithin_of_isOpen hU hp]
  have hh := (hT (X q) hq).comp q (chartConstSmooth_generic I a q ha u).contMDiffWithinAt
    (show MapsTo X U (Bundle.TotalSpace.proj ⁻¹' U) from fun _ h => h)
  exact hh.contMDiffAt (hU.mem_nhds hq)

theorem genericSignedCollarProductPullback_chartSmooth
    (Φ : OpenPartialHomeomorph M (B × ℝ))
    (hf : ContMDiffOn I (J.prod 𝓘(ℝ,ℝ)) ∞ Φ Φ.source)
    (seed : F →L[ℝ] F →L[ℝ] ℝ) {t : Finset B} (w : SmoothPartitionOfUnity t J B univ)
    (hw : w.IsSubordinate (fun i : t => (chartAt K i.val).source)) :
    ChartSmoothTensorOn I
      (genericSignedCollarProductPullback I J Φ (finiteSeedTensor J seed w)) Φ.source := by
  intro a q hq
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  apply contDiffWithinAt_clm_apply.mpr
  intro u
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  let f := fun p => (Φ p).1
  let r := fun p => (Φ p).2
  let X := fun p => (trivializationAt E (TangentSpace I) a).symmL ℝ p u
  let Y := fun p => (trivializationAt E (TangentSpace I) a).symmL ℝ p v
  have hfo : ContMDiffOn I J ∞ f Φ.source := contMDiff_fst.comp_contMDiffOn hf
  have hro : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ r Φ.source := contMDiff_snd.comp_contMDiffOn hf
  have hfx := mfderiv_along_constFrame I J f Φ.source Φ.open_source hfo a q hq.2 hq.1 u
  have hfy := mfderiv_along_constFrame I J f Φ.source Φ.open_source hfo a q hq.2 hq.1 v
  have hrx := mfderiv_along_constFrame I 𝓘(ℝ,ℝ) r Φ.source Φ.open_source hro a q hq.2 hq.1 u
  have hry := mfderiv_along_constFrame I 𝓘(ℝ,ℝ) r Φ.source Φ.open_source hro a q hq.2 hq.1 v
  have hF := finiteSeedTensor_smoothAt_along I J seed w hw f q
    (hfo.contMDiffAt (Φ.open_source.mem_nhds hq.2)) _ _ hfx hfy
  have hR := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ,ℝ))
  have hS := (hR.contMDiffAt.comp q hrx).mul (hR.contMDiffAt.comp q hry)
  have hfinal : ContMDiffAt I 𝓘(ℝ,ℝ) ∞
      (fun p => chartTensorRepr I
        (genericSignedCollarProductPullback I J Φ (finiteSeedTensor J seed w)) a p u v) q := by
    exact hF.add hS
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at hfinal
  exact hfinal


#print axioms genericSignedCollarTangentProduct_injective
#print axioms genericSignedCollarProductPullback_pos
#print axioms genericSignedCollarProductPullback_chartSmooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02

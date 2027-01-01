import Physical703IntrinsicNeighborhood
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem ambientPathLength_reverse (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
  (U : Set M) {a b : M} {l : ℝ} (h : ambientPathLength I G U a b l) :
    ambientPathLength I G U b a l := by
  induction h with
  | leg α sm inside =>
    let J := fun t : ℝ => 1-t
    have maps : MapsTo J (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) :=
      fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have smooth : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) 1 J := contMDiff_const.sub contMDiff_id
    have speed (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        ambientSpeed I G (α ∘ J) t = ambientSpeed I G α (J t) := by
      have dh : HasDerivAt J (-1) t := by simpa [J,id] using (hasDerivAt_id t).const_sub (1:ℝ)
      have hj : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) J t (1:ℝ) = -1 := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ J t (1:ℝ) = -1
        rw [fderiv_apply_one_eq_deriv, dh.deriv]
      have r := mfderiv_comp t ((sm _ (maps ht)).mdifferentiableAt (by simp)) ((smooth t).mdifferentiableAt (by simp))
      have v : mfderiv 𝓘(ℝ,ℝ) I (α ∘ J) t (1:ℝ) = -(mfderiv 𝓘(ℝ,ℝ) I α (J t) (1:ℝ)) := by
        rw [r]
        change mfderiv 𝓘(ℝ,ℝ) I α (J t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) J t 1) = _
        erw [hj]
        exact map_neg _ (1:ℝ)
      let B := G (α (J t))
      let w := mfderiv 𝓘(ℝ,ℝ) I α (J t) (1:ℝ)
      calc
        _ = Real.sqrt (B (-w) (-w)) := congrArg (fun z : TangentSpace I (α (J t))=>Real.sqrt (B z z)) v
        _ = _ := by change Real.sqrt (B (-w) (-w)) = Real.sqrt (B w w); simp
    have len : (∫ t in (0:ℝ)..1,ambientSpeed I G (α ∘ J) t) = ∫ t in (0:ℝ)..1,ambientSpeed I G α t := by
      calc
        _ = ∫ t in (0:ℝ)..1,ambientSpeed I G α (J t) := intervalIntegral.integral_congr (by
          intro t ht
          exact speed t (by simpa [uIcc_of_le zero_le_one] using ht))
        _ = _ := by simp [J]
    have ri := ambientPathLength.leg (I:=I) (G:=G) (U:=U) (α ∘ J)
      (fun t ht => (sm (J t) (maps ht)).comp t (smooth t)) (inside.comp maps)
    rw [len] at ri
    simpa [J,Function.comp_apply] using ri
  | join _ _ h1 h2 => simpa only [add_comm] using (ambientPathLength.join h2 h1)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem ambientIntrinsic_symm (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
  (U : Set M) (a b : M) : ambientIntrinsic I G U a b = ambientIntrinsic I G U b a := by
  have h (x y : M) : ambientIntrinsic I G U x y ≤ ambientIntrinsic I G U y x := by
    apply le_iInf
    intro s
    exact iInf_le (fun t : {l : ℝ // ambientPathLength I G U x y l} => ENNReal.ofReal t.val)
      ⟨s.val,ambientPathLength_reverse I G U s.property⟩
  exact le_antisymm (h a b) (h b a)

theorem ambientIntrinsic_triangle (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
  (U : Set M) (a b c : M) : ambientIntrinsic I G U a c ≤ ambientIntrinsic I G U a b + ambientIntrinsic I G U b c := by
  unfold ambientIntrinsic
  rw [ENNReal.iInf_add]
  apply le_iInf; intro s
  rw [ENNReal.add_iInf]
  apply le_iInf; intro t
  rw [← ENNReal.ofReal_add (ambientPathLength_nonneg I s.property) (ambientPathLength_nonneg I t.property)]
  exact iInf_le (fun l : {j : ℝ // ambientPathLength I G U a c j} => ENNReal.ofReal l.val)
    ⟨s.val+t.val,ambientPathLength.join s.property t.property⟩
#print axioms ambientPathLength_reverse
#print axioms ambientIntrinsic_symm
#print axioms ambientIntrinsic_triangle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

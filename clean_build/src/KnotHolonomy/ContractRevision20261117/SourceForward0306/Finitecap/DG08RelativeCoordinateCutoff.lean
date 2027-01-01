import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08RelativeCoordinatePrism

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Metric
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [SigmaCompactSpace M] [T2Space M]

variable (IM : ModelWithCorners ℝ E H) [IsManifold IM ∞ M]
variable (f : C(M,F)) (b : M → ℝ)

/-- A smooth cutoff localizes the relative convex prism. Approximation
tolerance can be arbitrarily smaller than the margin to the ball,
support is fixed at all times, and the new map is smooth both where
the old map was smooth and on the open plateau of the cutoff. -/
theorem relative_coordinate_cutoff_smoothing
    (hbs : ContMDiff IM 𝓘(ℝ,ℝ) ∞ b) (hb : ∀ p, b p ∈ Icc (0:ℝ) 1)
    (c : F) (r₀ r ε : ℝ) (hε : 0 < ε) (hr : r₀ + ε ≤ r)
    (hf : ∀ p, dist (f p) c < r₀)
    {S U V : Set M} (hS : IsClosed S) (hUo : IsOpen U) (hU : U ∈ nhdsSet S)
    (hSmooth : ContMDiffOn IM 𝓘(ℝ,F) ∞ f U) (hV : IsOpen V) (hplateau : EqOn b (fun _ => 1) V) :
    ∃ (g : C(M,F)) (P : f.Homotopy g),
      ContMDiffOn IM 𝓘(ℝ,F) ∞ g (U ∪ V) ∧
      (∀ z, P z ∈ ball c r ∧ dist (P z) (f z.2) < ε) ∧
      ∀ t : I, ∀ p : M, p ∈ S ∨ b p = 0 → P (t,p) = f p := by
  obtain ⟨k,hk,hEq,_⟩ := f.continuous.exists_contMDiff_approx_and_eqOn IM ⊤
    (ε := fun _ => ε) continuous_const (fun _ => hε) hS hU hSmooth
  let g : C(M,F) := ⟨fun p => (1-b p) • f p + b p • k p,
    (continuous_const.sub hbs.continuous).smul f.continuous |>.add
      (hbs.continuous.smul k.contMDiff.continuous)⟩
  let a : I×M → ℝ := fun z => z.1.val * b z.2
  have hac : Continuous a :=
    (continuous_subtype_val.comp continuous_fst).mul (hbs.continuous.comp continuous_snd)
  let P : f.Homotopy g :=
    { toFun := fun z => (1-a z) • f z.2 + a z • k z.2
      continuous_toFun := ((continuous_const.sub hac).smul (f.continuous.comp continuous_snd)).add
        (hac.smul (k.contMDiff.continuous.comp continuous_snd))
      map_zero_left := by intro p; simp [a]
      map_one_left := by intro p; change _ = (1-b p) • f p + b p • k p; simp [a] }
  refine ⟨g,P,?_,?_,?_⟩
  · have hu : ContMDiffOn IM 𝓘(ℝ,F) ∞ g U :=
      ((contMDiffOn_const.sub hbs.contMDiffOn).smul hSmooth).add
        (hbs.contMDiffOn.smul k.contMDiff.contMDiffOn)
    have hv : ContMDiffOn IM 𝓘(ℝ,F) ∞ g V := by
      apply k.contMDiff.contMDiffOn.congr
      intro p hp
      change (1-b p) • f p + b p • k p = k p
      simp [hplateau hp]
    intro p hp
    rcases hp with hp | hp
    · exact (hu.contMDiffAt (hUo.mem_nhds hp)).contMDiffWithinAt
    · exact (hv.contMDiffAt (hV.mem_nhds hp)).contMDiffWithinAt
  · intro z
    have ha₀ : 0 ≤ a z := mul_nonneg z.1.property.1 (hb z.2).1
    have ha₁ : a z ≤ 1 := (mul_le_of_le_one_left (hb z.2).1 z.1.property.2).trans (hb z.2).2
    have he : P z - f z.2 = a z • (k z.2 - f z.2) := by
      change (1-a z) • f z.2 + a z • k z.2 - f z.2 = _
      rw [sub_smul,one_smul,smul_sub]
      abel
    have hd : dist (P z) (f z.2) < ε := by
      rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg ha₀,←dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg ha₁).trans_lt (hk z.2)
    refine ⟨mem_ball.mpr ?_,hd⟩
    exact (dist_triangle (P z) (f z.2) c).trans_lt
      ((add_lt_add hd (hf z.2)).trans_le (by linarith))
  · intro t p hp
    change (1-a (t,p)) • f p + a (t,p) • k p = f p
    rcases hp with hp | hp
    · rw [hEq hp,←add_smul,sub_add_cancel,one_smul]
    · simp [a,hp]

#print axioms relative_coordinate_cutoff_smoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08

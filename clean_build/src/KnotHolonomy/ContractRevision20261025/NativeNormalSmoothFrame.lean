import KnotHolonomy.ContractRevision20261025.NativeNormalDeterminantDuality
import KnotHolonomy.ContractRevision20261025.NativePaperPhysicalDictionary
import KnotHolonomy.ContractRevision20261025.NativeNormalFrameValues
import KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths

/-! Smooth local native frame construction on the original ambient bundle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold ComplexConjugate
namespace KnotHolonomy.ContractRevision20261025.NativeNormalSmoothFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDNormalConventions
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem open_restriction_contMDiff (U : TopologicalSpace.Opens (Completion.Ambient d))
    (s : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,s p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) →
    let inc : C(U,Completion.Ambient d) := ⟨Subtype.val,continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := ((inc : U → Completion.Ambient d) *ᵖ S.bundle.AmbientFiber))
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun q : U => (⟨q,s q.val⟩ : TotalSpace ASDSectors.SU2Model
        ((inc : U → Completion.Ambient d) *ᵖ S.bundle.AmbientFiber))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  intro hs
  let inc : C(U,Completion.Ambient d) := ⟨Subtype.val,continuous_subtype_val⟩
  letI := FiberBundle.pullback (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber) inc
  letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := ((inc : U → Completion.Ambient d) *ᵖ S.bundle.AmbientFiber))
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
    (fun q : U => (⟨q,s q.val⟩ : TotalSpace ASDSectors.SU2Model
      ((inc : U → Completion.Ambient d) *ᵖ S.bundle.AmbientFiber)))
  intro q
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have hc := (Bundle.contMDiffAt_totalSpace.mp (hs q.val)).2
  exact hc.comp q contMDiff_subtype_val.contMDiffAt


theorem open_lift_contMDiff (U : TopologicalSpace.Opens (Completion.Ambient d))
    (s : ∀ q : U, S.bundle.AmbientFiber q.val) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    let inc : C(U,Completion.Ambient d) := ⟨Subtype.val,continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := ((inc : U → Completion.Ambient d) *ᵖ S.bundle.AmbientFiber))
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun q : U => (⟨q,s q⟩ : TotalSpace ASDSectors.SU2Model
        ((inc : U → Completion.Ambient d) *ᵖ S.bundle.AmbientFiber))) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun q : U => (⟨q.val,s q⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  let inc : C(U,Completion.Ambient d) := ⟨Subtype.val,continuous_subtype_val⟩
  letI := FiberBundle.pullback (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber) inc
  letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := ((inc : U → Completion.Ambient d) *ᵖ S.bundle.AmbientFiber))
  change (ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
    (fun q : U => (⟨q,s q⟩ : TotalSpace ASDSectors.SU2Model
      ((inc : U → Completion.Ambient d) *ᵖ S.bundle.AmbientFiber)))) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun q : U => (⟨q.val,s q⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber))
  intro hs q
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiff_subtype_val.contMDiffAt, ?_⟩
  exact (Bundle.contMDiffAt_totalSpace.mp (hs q)).2

theorem projected_restriction_contMDiff
    (s : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,s p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) →
    let U := S.normalReduction.neighborhood
    let inc : C(U,Completion.Ambient d) := ⟨Subtype.val,continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := ((inc : U → Completion.Ambient d) *ᵖ S.bundle.AmbientFiber))
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun q : U => (⟨q,S.normalReduction.projection q (s q.val)⟩ : TotalSpace ASDSectors.SU2Model
        ((inc : U → Completion.Ambient d) *ᵖ S.bundle.AmbientFiber))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  intro hs
  let U := S.normalReduction.neighborhood
  let inc : C(U,Completion.Ambient d) := ⟨Subtype.val,continuous_subtype_val⟩
  letI := FiberBundle.pullback (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber) inc
  letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := ((inc : U → Completion.Ambient d) *ᵖ S.bundle.AmbientFiber))
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
    (fun q : U => (⟨q,S.normalReduction.projection q (s q.val)⟩ : TotalSpace ASDSectors.SU2Model
      ((inc : U → Completion.Ambient d) *ᵖ S.bundle.AmbientFiber)))
  exact S.normalReduction.smooth.comp (open_restriction_contMDiff S S.normalReduction.neighborhood s hs)


theorem original_projectedSection_eq
    (s : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p)
    (q : S.normalReduction.neighborhood) :
    ASDReference.projectedSection S.bundle S.normalReduction s q.val =
      S.normalReduction.projection q (s q.val) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.bundle.bundle.normedFiber
  change (if hq : q.val ∈ S.normalReduction.neighborhood then
    S.normalReduction.projection ⟨q.val,hq⟩ (s q.val) else (0 : S.bundle.AmbientFiber q.val)) = _
  rw [dif_pos q.property]

theorem original_projectedSection_contMDiffOn
    (s : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,s p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) →
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,ASDReference.projectedSection S.bundle S.normalReduction s p⟩ :
        TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) S.normalReduction.neighborhood := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  intro hs
  have hproj := projected_restriction_contMDiff S s hs
  have hlift := open_lift_contMDiff S S.normalReduction.neighborhood
    (fun q => S.normalReduction.projection q (s q.val)) hproj
  have hcomp : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun q : S.normalReduction.neighborhood =>
        (⟨q.val,ASDReference.projectedSection S.bundle S.normalReduction s q.val⟩ :
          TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) := by
    convert hlift using 1
    funext q
    rw [original_projectedSection_eq S s q]
  intro q hq
  exact ((contMDiffAt_subtype_iff (I := 𝓡 4)
    (I' := (𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model))
    (U := S.normalReduction.neighborhood) (x := ⟨q,hq⟩)
    (f := fun p => (⟨p,ASDReference.projectedSection S.bundle S.normalReduction s p⟩ :
      TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber))).mp (hcomp ⟨q,hq⟩)).contMDiffWithinAt


/-- The original smooth bundle admits actual global smooth sections whose germs
are in the native eigenline and its orthogonal complement. At the specified
point the pair is normalized and has the prescribed determinant one. -/
theorem original_smooth_eigenpair_germs (q : S.normalReduction.neighborhood) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := S.bundle.bundle.realVectorBundle
    letI := S.bundle.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    ∃ s t : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
        (fun p => (⟨p,s p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) ∧
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
        (fun p => (⟨p,t p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) ∧
      ‖s q.val‖ = 1 ∧ ‖t q.val‖ = 1 ∧
      S.bundle.bundle.determinant q.val ![s q.val,t q.val] = 1 ∧
      (∀ᶠ p in 𝓝 q.val, ∃ hp : p ∈ S.normalReduction.neighborhood,
        S.normalReduction.projection ⟨p,hp⟩ (s p) = s p ∧
        S.normalReduction.projection ⟨p,hp⟩ (t p) = 0) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := S.bundle.bundle.realVectorBundle
  letI := S.bundle.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  letI := S.completion.ambientT2
  obtain ⟨s0,t0,hs0,ht0,hPs0,hPt0,hns0,hnt0,host0,hdet0⟩ :=
    NativeNormalFrameValues.original_smooth_pair_values S q
  have hsp := original_projectedSection_contMDiffOn S s0 hs0
  have htq := ht0.contMDiffOn.sub_section (original_projectedSection_contMDiffOn S t0 ht0)
  obtain ⟨s,hs,hsg⟩ :=
    KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization.exists_smooth_section_germ_on_open
      (𝓡 4) (F := ASDSectors.SU2Model) S.normalReduction.neighborhood.isOpen hsp q.property
  obtain ⟨t,ht,htg⟩ :=
    KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization.exists_smooth_section_germ_on_open
      (𝓡 4) (F := ASDSectors.SU2Model) S.normalReduction.neighborhood.isOpen htq q.property
  have hsv : s q.val = s0 q.val := by
    rw [hsg.self_of_nhds, original_projectedSection_eq S s0 q, hPs0]
  have htv : t q.val = t0 q.val := by
    rw [htg.self_of_nhds]
    change t0 q.val - ASDReference.projectedSection S.bundle S.normalReduction t0 q.val = _
    rw [original_projectedSection_eq S t0 q, hPt0, sub_zero]
  refine ⟨s,t,hs,ht,?_,?_,?_,?_⟩
  · simpa only [hsv] using hns0
  · simpa only [htv] using hnt0
  · simpa only [hsv,htv] using hdet0
  · filter_upwards [hsg,htg,S.normalReduction.neighborhood.isOpen.mem_nhds q.property] with p hsp htp hp
    refine ⟨hp,?_,?_⟩
    · rw [hsp,original_projectedSection_eq S s0 ⟨p,hp⟩]
      exact S.normalReduction.idempotent ⟨p,hp⟩ (s0 p)
    · rw [htp]
      change S.normalReduction.projection ⟨p,hp⟩
        (t0 p - ASDReference.projectedSection S.bundle S.normalReduction t0 p) = 0
      rw [original_projectedSection_eq S t0 ⟨p,hp⟩,map_sub,
        S.normalReduction.idempotent ⟨p,hp⟩ (t0 p),sub_self]


theorem original_norm_contMDiffAt
    (s : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p)
    (x : Completion.Ambient d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := S.bundle.bundle.complexVectorBundle
    letI := S.bundle.bundle.realVectorBundle
    letI := S.bundle.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,s p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) →
    ‖s x‖ ≠ 0 → ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => ‖s p‖) x := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := S.bundle.bundle.complexVectorBundle
  letI := S.bundle.bundle.realVectorBundle
  letI := S.bundle.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  intro hs hn
  have hsq : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => ‖s p‖ ^ 2) x :=
    (S.bundle.bundle.normSquare_smooth.comp hs) x
  have hn2 : ‖s x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have h := (Real.contDiffAt_sqrt hn2).comp_contMDiffAt
    (f := fun p : Completion.Ambient d => ‖s p‖ ^ 2) (x := x) hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm] using h

theorem original_complex_smul_contMDiffAt
    (f : Completion.Ambient d → ℂ)
    (s : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p)
    (x : Completion.Ambient d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := S.bundle.bundle.complexVectorBundle
    letI := S.bundle.bundle.realVectorBundle
    letI := S.bundle.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f x →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,s p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) x →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,f p • s p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) x := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := S.bundle.bundle.complexVectorBundle
  letI := S.bundle.bundle.realVectorBundle
  letI := S.bundle.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  intro hf hs
  let e := trivializationAt ASDSectors.SU2Model S.bundle.AmbientFiber x
  have hc := (Bundle.contMDiffAt_totalSpace.mp hs).2
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have hmul : ContDiff ℝ ∞ (fun z : ℂ × ASDSectors.SU2Model => z.1 • z.2) :=
    contDiff_fst.smul contDiff_snd
  apply (hmul.contMDiff.contMDiffAt.comp x (hf.prodMk_space hc)).congr_of_eventuallyEq
  have he : ∀ᶠ y in 𝓝 x, y ∈ e.baseSet :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  filter_upwards [he] with y hy
  change (e ⟨y,f y • s y⟩).2 = f y • (e ⟨y,s y⟩).2
  simp only [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hy, map_smul]

theorem original_normalize_contMDiffAt
    (s : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p)
    (x : Completion.Ambient d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := S.bundle.bundle.complexVectorBundle
    letI := S.bundle.bundle.realVectorBundle
    letI := S.bundle.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,s p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) →
    ‖s x‖ ≠ 0 →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,(‖s p‖ : ℂ)⁻¹ • s p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) x := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := S.bundle.bundle.complexVectorBundle
  letI := S.bundle.bundle.realVectorBundle
  letI := S.bundle.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  intro hs hn
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => (‖s p‖ : ℂ)) x :=
    Complex.ofRealCLM.contMDiff.contMDiffAt.comp x (original_norm_contMDiffAt S s x hs hn)
  have hinv : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (‖s x‖ : ℂ) :=
    contDiffAt_id.inv (Complex.ofReal_ne_zero.mpr hn)
  exact original_complex_smul_contMDiffAt S (fun p => (‖s p‖ : ℂ)⁻¹) s x
    (hinv.comp_contMDiffAt (f := fun p : Completion.Ambient d => (‖s p‖ : ℂ)) (x := x) hc) (hs x)


section PairCoordinates
universe v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem orthonormal_pair (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : inner ℂ v w = 0) : Orthonormal ℂ ![v,w] := by
  rw [orthonormal_iff_ite]
  intro i j
  have hwv : inner ℂ w v = 0 := by rw [inner_eq_zero_symm]; exact hvw
  fin_cases i <;> fin_cases j <;>
    simp [inner_self_eq_norm_sq_to_K, hv, hw, hvw, hwv]

def pairBasis (v w : V) (hV : Module.finrank ℂ V = 2)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℂ v w = 0) :
    OrthonormalBasis (Fin 2) ℂ V :=
  OrthonormalBasis.mk (orthonormal_pair v w hv hw hvw) (by
    rw [(orthonormal_pair v w hv hw hvw).linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp [hV])])

theorem pairBasis_zero (v w : V) (hV : Module.finrank ℂ V = 2)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℂ v w = 0) :
    pairBasis v w hV hv hw hvw 0 = v := by
  simp only [pairBasis, OrthonormalBasis.coe_mk, Matrix.cons_val_zero]

theorem pairBasis_one (v w : V) (hV : Module.finrank ℂ V = 2)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℂ v w = 0) :
    pairBasis v w hV hv hw hvw 1 = w := by
  simp only [pairBasis, OrthonormalBasis.coe_mk, Matrix.cons_val_one, Matrix.cons_val_zero]

def pairCoordinates (v w : V) (hV : Module.finrank ℂ V = 2)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℂ v w = 0) :
    V ≃ₗᵢ[ℂ] ASDSectors.SU2Model := (pairBasis v w hV hv hw hvw).repr

theorem pairCoordinates_symm_apply (v w : V) (hV : Module.finrank ℂ V = 2)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℂ v w = 0)
    (z : ASDSectors.SU2Model) :
    (pairCoordinates v w hV hv hw hvw).symm z = z 0 • v + z 1 • w := by
  change (pairBasis v w hV hv hw hvw).repr.symm z = _
  rw [← OrthonormalBasis.sum_repr_symm]
  simp only [Fin.sum_univ_two, pairBasis_zero, pairBasis_one]

theorem pairCoordinates_projection (v w : V) (hV : Module.finrank ℂ V = 2)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℂ v w = 0)
    (P : V →L[ℂ] V) (hPv : P v = v) (hPw : P w = 0) (x : V) :
    pairCoordinates v w hV hv hw hvw (P x) = WithLp.toLp 2
      (fun i : Fin 2 => if i = 0 then pairCoordinates v w hV hv hw hvw x 0 else 0) := by
  let c := pairCoordinates v w hV hv hw hvw
  apply c.symm.injective
  rw [c.symm_apply_apply]
  have hx : x = c.symm (c x) := (c.symm_apply_apply x).symm
  rw [show c.symm (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then c x 0 else 0)) =
      c x 0 • v from by
    dsimp only [c]
    rw [pairCoordinates_symm_apply]
    simp]
  calc P x = P (c.symm (c x)) := congrArg P hx
    _ = c x 0 • v := by
      change P ((pairCoordinates v w hV hv hw hvw).symm (c x)) = _
      rw [pairCoordinates_symm_apply,map_add,map_smul,map_smul,hPv,hPw,smul_zero,add_zero]

theorem determinant_pair_same (D : V [⋀^Fin 2]→L[ℂ] ℂ) (v : V) : D ![v,v] = 0 :=
  D.map_eq_zero_of_eq ![v,v] (i := 0) (j := 1) rfl (by decide)

theorem determinant_pair_swap (D : V [⋀^Fin 2]→L[ℂ] ℂ) (v w : V) :
    D ![w,v] = -D ![v,w] := by
  have h := D.toAlternatingMap.map_swap (v := ![v,w]) (i := 0) (j := 1) (by decide)
  have he : (![v,w] ∘ Equiv.swap (0 : Fin 2) 1) = ![w,v] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h
  exact h

theorem pairCoordinates_determinant (v w : V) (hV : Module.finrank ℂ V = 2)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℂ v w = 0)
    (D : V [⋀^Fin 2]→L[ℂ] ℂ) (hD : D ![v,w] = 1) (x y : V) :
    D ![x,y] = pairCoordinates v w hV hv hw hvw x 0 * pairCoordinates v w hV hv hw hvw y 1 -
      pairCoordinates v w hV hv hw hvw x 1 * pairCoordinates v w hV hv hw hvw y 0 := by
  letI : FiniteDimensional ℂ V := Module.finite_of_finrank_eq_succ (n := 1) hV
  let c := pairCoordinates v w hV hv hw hvw
  have hx : x = c x 0 • v + c x 1 • w := by
    rw [← pairCoordinates_symm_apply v w hV hv hw hvw (c x)]
    exact (c.symm_apply_apply x).symm
  have hy : y = c y 0 • v + c y 1 • w := by
    rw [← pairCoordinates_symm_apply v w hV hv hw hvw (c y)]
    exact (c.symm_apply_apply y).symm
  have hwv : D ![w,v] = -1 := by rw [determinant_pair_swap,hD]
  change D ![x,y] = c x 0 * c y 1 - c x 1 * c y 0
  calc D ![x,y] = NativeNormalDeterminantDuality.determinantBilinear D x y :=
      (NativeNormalDeterminantDuality.determinantBilinear_apply D x y).symm
    _ = NativeNormalDeterminantDuality.determinantBilinear D
        (c x 0 • v + c x 1 • w) (c y 0 • v + c y 1 • w) := by rw [← hx,← hy]
    _ = c x 0 * c y 1 - c x 1 * c y 0 := by
      simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul,NativeNormalDeterminantDuality.determinantBilinear_apply,
        determinant_pair_same,hD,hwv]
      ring

end PairCoordinates


/-- Smooth normalization of the actual first native eigenline germ. -/
theorem original_smooth_normalized_first_germ (q : S.normalReduction.neighborhood) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := S.bundle.bundle.complexVectorBundle
    letI := S.bundle.bundle.realVectorBundle
    letI := S.bundle.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    ∃ e t : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
        (fun p => (⟨p,e p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) ∧
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
        (fun p => (⟨p,t p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) ∧
      S.bundle.bundle.determinant q.val ![e q.val,t q.val] = 1 ∧
      (∀ᶠ p in 𝓝 q.val, ∃ hp : p ∈ S.normalReduction.neighborhood,
        S.normalReduction.projection ⟨p,hp⟩ (e p) = e p ∧
        S.normalReduction.projection ⟨p,hp⟩ (t p) = 0 ∧ ‖e p‖ = 1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := S.bundle.bundle.complexVectorBundle
  letI := S.bundle.bundle.realVectorBundle
  letI := S.bundle.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  letI := S.completion.ambientT2
  obtain ⟨s,t,hs,ht,hns,hnt,hdet,hg⟩ := original_smooth_eigenpair_germs S q
  let U : Set (Completion.Ambient d) := {p | ‖s p‖ ^ 2 ≠ 0}
  have hc : Continuous (fun p : Completion.Ambient d => ‖s p‖ ^ 2) :=
    (S.bundle.bundle.normSquare_smooth.comp hs).continuous
  have hU : IsOpen U := (isOpen_ne : IsOpen {r : ℝ | r ≠ 0}).preimage hc
  have hqU : q.val ∈ U := by
    change ‖s q.val‖ ^ 2 ≠ 0
    rw [hns]
    norm_num
  have hn (p : Completion.Ambient d) (hp : p ∈ U) : ‖s p‖ ≠ 0 := by
    intro h
    apply hp
    simp only [h,zero_pow (by decide : 2 ≠ 0)]
  have hnorm : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,(‖s p‖ : ℂ)⁻¹ • s p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) U := by
    intro p hp
    exact (original_normalize_contMDiffAt S s p hs (hn p hp)).contMDiffWithinAt
  obtain ⟨e,he,heg⟩ :=
    KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization.exists_smooth_section_germ_on_open
      (𝓡 4) (F := ASDSectors.SU2Model) hU hnorm hqU
  have hev : e q.val = s q.val := by
    rw [heg.self_of_nhds,hns]
    norm_num
  refine ⟨e,t,he,ht,?_,?_⟩
  · simpa only [hev] using hdet
  · filter_upwards [hg,heg,hU.mem_nhds hqU] with p hgp hep hpU
    obtain ⟨hp,hps,hpt⟩ := hgp
    refine ⟨hp,?_,hpt,?_⟩
    · rw [hep,map_smul,hps]
    · rw [hep,norm_smul,norm_inv,Complex.norm_real,norm_norm]
      exact inv_mul_cancel₀ (hn p hpU)


/-- Actual smooth unitary determinant-one pair germs, in the original native
first line and its original orthogonal complement, at every reduction point. -/
theorem original_smooth_unitary_pair_germs (q : S.normalReduction.neighborhood) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := S.bundle.bundle.complexVectorBundle
    letI := S.bundle.bundle.realVectorBundle
    letI := S.bundle.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    ∃ e f : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
        (fun p => (⟨p,e p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) ∧
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
        (fun p => (⟨p,f p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) ∧
      (∀ᶠ p in 𝓝 q.val, ∃ hp : p ∈ S.normalReduction.neighborhood,
        S.normalReduction.projection ⟨p,hp⟩ (e p) = e p ∧
        S.normalReduction.projection ⟨p,hp⟩ (f p) = 0 ∧
        ‖e p‖ = 1 ∧ ‖f p‖ = 1 ∧ inner ℂ (e p) (f p) = 0 ∧
        S.bundle.bundle.determinant p ![e p,f p] = 1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := S.bundle.bundle.complexVectorBundle
  letI := S.bundle.bundle.realVectorBundle
  letI := S.bundle.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  letI := S.completion.ambientT2
  obtain ⟨e,t,he,ht,hdetq,hg⟩ := original_smooth_normalized_first_germ S q
  let delta : Completion.Ambient d → ℂ := fun p => S.bundle.bundle.determinant p ![e p,t p]
  have hdelta : ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ delta :=
    S.bundle.bundle.determinant_smooth e t he ht
  let U : Set (Completion.Ambient d) := {p | delta p ≠ 0}
  have hU : IsOpen U := (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).preimage hdelta.continuous
  have hqU : q.val ∈ U := by
    change S.bundle.bundle.determinant q.val ![e q.val,t q.val] ≠ 0
    rw [hdetq]
    exact one_ne_zero
  have hcorrect : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,(delta p)⁻¹ • t p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) U := by
    intro p hp
    have hinv : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (delta p) := contDiffAt_id.inv hp
    exact (original_complex_smul_contMDiffAt S (fun y => (delta y)⁻¹) t p
      (hinv.comp_contMDiffAt (f := delta) (x := p) (hdelta p)) (ht p)).contMDiffWithinAt
  obtain ⟨f,hf,hfg⟩ :=
    KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization.exists_smooth_section_germ_on_open
      (𝓡 4) (F := ASDSectors.SU2Model) hU hcorrect hqU
  refine ⟨e,f,he,hf,?_⟩
  filter_upwards [hg,hfg,hU.mem_nhds hqU] with p hgp hfp hpU
  obtain ⟨hp,hpe,hpt,hne⟩ := hgp
  have hpf : S.normalReduction.projection ⟨p,hp⟩ (f p) = 0 := by
    rw [hfp,map_smul,hpt,smul_zero]
  have hi : inner ℂ (e p) (f p) = 0 := by
    have hh := S.normalReduction.hermitian ⟨p,hp⟩ (e p) (f p)
    rw [hpe,hpf,inner_zero_right] at hh
    exact hh
  have hd : S.bundle.bundle.determinant p ![e p,f p] = 1 := by
    letI : FiniteDimensional ℂ (S.bundle.AmbientFiber p) :=
      VectorBundle.finiteDimensional ℂ ASDSectors.SU2Model S.bundle.AmbientFiber p
    rw [hfp,← NativeNormalDeterminantDuality.determinantBilinear_apply,
      map_smul,smul_eq_mul,NativeNormalDeterminantDuality.determinantBilinear_apply]
    exact inv_mul_cancel₀ hpU
  have hnf : ‖f p‖ = 1 := by
    have hn := S.bundle.bundle.determinant_normalized p (e p) (f p)
    rw [hd,norm_one,one_pow,hne,one_pow,one_mul,hi,norm_zero,
      zero_pow (by decide : 2 ≠ 0),sub_zero] at hn
    nlinarith [norm_nonneg (f p)]
  exact ⟨hp,hpe,hpf,hne,hnf,hi,hd⟩


/-- Smooth reconstruction on the unchanged complement from the actual ambient
sections and the two literal complex coordinates. -/
theorem original_pair_reconstruction_smooth
    (U : TopologicalSpace.Opens (ASDGeometry.Complement S.completion))
    (e f : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := S.bundle.bundle.complexVectorBundle
    letI := S.bundle.bundle.realVectorBundle
    letI := S.bundle.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,e p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun p => (⟨p,f p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun z : U × ASDSectors.SU2Model =>
        (⟨z.1.val,z.2 0 • e z.1.val.val + z.2 1 • f z.1.val.val⟩ :
          TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := S.bundle.bundle.complexVectorBundle
  letI := S.bundle.bundle.realVectorBundle
  letI := S.bundle.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  intro he hf
  have heC : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun q : ASDGeometry.Complement S.completion =>
        (⟨q,e q.val⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) :=
    open_restriction_contMDiff S S.completion.complementOpen e he
  have hfC : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun q : ASDGeometry.Complement S.completion =>
        (⟨q,f q.val⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) :=
    open_restriction_contMDiff S S.completion.complementOpen f hf
  let b : U × ASDSectors.SU2Model → ASDGeometry.Complement S.completion := fun z => z.1.val
  have hb : ContMDiff ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) (𝓡 4) ∞ b :=
    contMDiff_subtype_val.comp contMDiff_fst
  have heB := heC.comp hb
  have hfB := hfC.comp hb
  have hi (i : Fin 2) : ContMDiff ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) 𝓘(ℝ,ℂ) ∞
      (fun z : U × ASDSectors.SU2Model => z.2 i) :=
    ((EuclideanSpace.proj i : ASDSectors.SU2Model →L[ℂ] ℂ).restrictScalars ℝ).contMDiff.comp contMDiff_snd
  have hmul : ContDiff ℝ ∞ (fun z : ℂ × ASDSectors.SU2Model => z.1 • z.2) :=
    contDiff_fst.smul contDiff_snd
  intro z
  let t := trivializationAt ASDSectors.SU2Model S.bundle.Fiber (b z)
  have hec := (Bundle.contMDiffAt_totalSpace.mp (heB z)).2
  have hfc := (Bundle.contMDiffAt_totalSpace.mp (hfB z)).2
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hb z,?_⟩
  have h0 := hmul.contMDiff.contMDiffAt.comp z ((hi 0 z).prodMk_space hec)
  have h1 := hmul.contMDiff.contMDiffAt.comp z ((hi 1 z).prodMk_space hfc)
  apply (h0.add h1).congr_of_eventuallyEq
  have ht : ∀ᶠ y in 𝓝 z, b y ∈ t.baseSet := (hb.continuous.continuousAt (x := z)).eventually
    (t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))
  filter_upwards [ht] with y hy
  change (t ⟨b y,y.2 0 • e (b y).val + y.2 1 • f (b y).val⟩).2 =
    y.2 0 • (t ⟨b y,e (b y).val⟩).2 + y.2 1 • (t ⟨b y,f (b y).val⟩).2
  simp only [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ t hy,map_add,map_smul]


/-- An actual original native unitary frame is constructed near every point of
the original ambient normal reduction. Its domain covers every complement
point in the same chosen ambient neighborhood. -/
theorem original_extended_frame_near (q : S.normalReduction.neighborhood) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := S.bundle.bundle.complexVectorBundle
    letI := S.bundle.bundle.realVectorBundle
    letI := S.bundle.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    ∃ (V : TopologicalSpace.Opens (Completion.Ambient d)) (F : NativeLocalFrame S)
      (e f : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p),
      q.val ∈ V ∧ (V : Set (Completion.Ambient d)) ⊆ S.normalReduction.neighborhood ∧
      (∀ p : ASDGeometry.Complement S.completion, p.val ∈ V → p ∈ F.domain) ∧
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
        (fun p => (⟨p,e p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) ∧
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
        (fun p => (⟨p,f p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) ∧
      ∀ (p : F.domain) (z : ASDSectors.SU2Model),
        (F.coordinates p).symm z = z 0 • e p.val.val + z 1 • f p.val.val := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := S.bundle.bundle.complexVectorBundle
  letI := S.bundle.bundle.realVectorBundle
  letI := S.bundle.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  obtain ⟨e,f,he,hf,hg⟩ := original_smooth_unitary_pair_germs S q
  obtain ⟨W,hWG,hW,hqW⟩ := mem_nhds_iff.mp hg
  let V : TopologicalSpace.Opens (Completion.Ambient d) := ⟨W,hW⟩
  let D : TopologicalSpace.Opens (ASDGeometry.Complement S.completion) :=
    ⟨{p | p.val ∈ W}, hW.preimage continuous_subtype_val⟩
  have hpairs (p : D) : ∃ hp : p.val.val ∈ S.normalReduction.neighborhood,
      S.normalReduction.projection ⟨p.val.val,hp⟩ (e p.val.val) = e p.val.val ∧
      S.normalReduction.projection ⟨p.val.val,hp⟩ (f p.val.val) = 0 ∧
      ‖e p.val.val‖ = 1 ∧ ‖f p.val.val‖ = 1 ∧ inner ℂ (e p.val.val) (f p.val.val) = 0 ∧
      S.bundle.bundle.determinant p.val.val ![e p.val.val,f p.val.val] = 1 := hWG p.property
  have hdim (p : D) : Module.finrank ℂ (S.bundle.Fiber p.val) = 2 :=
    NativeNormalDeterminantDuality.actualAmbientFiber_finrank S p.val.val
  let C (p : D) : S.bundle.Fiber p.val ≃ₗᵢ[ℂ] ASDSectors.SU2Model :=
    pairCoordinates (e p.val.val) (f p.val.val) (hdim p)
      (hpairs p).choose_spec.2.2.1 (hpairs p).choose_spec.2.2.2.1
      (hpairs p).choose_spec.2.2.2.2.1
  let F : NativeLocalFrame S := {
    domain := D
    coordinates := C
    inverse_smooth := by
      simpa only [C,pairCoordinates_symm_apply] using
        original_pair_reconstruction_smooth S D e f he hf
    native_first := by
      intro p hp v
      exact pairCoordinates_projection (e p.val.val) (f p.val.val) (hdim p)
        (hpairs p).choose_spec.2.2.1 (hpairs p).choose_spec.2.2.2.1
        (hpairs p).choose_spec.2.2.2.2.1 (S.normalReduction.projection ⟨p.val.val,hp⟩)
        (hpairs p).choose_spec.1 (hpairs p).choose_spec.2.1 v
    determinant := by
      intro p v w
      exact pairCoordinates_determinant (e p.val.val) (f p.val.val) (hdim p)
        (hpairs p).choose_spec.2.2.1 (hpairs p).choose_spec.2.2.2.1
        (hpairs p).choose_spec.2.2.2.2.1 (S.bundle.bundle.determinant p.val.val)
        (hpairs p).choose_spec.2.2.2.2.2 v w }
  refine ⟨V,F,e,f,hqW,?_,?_,he,hf,?_⟩
  · intro p hp
    exact (hWG hp).choose
  · intro p hp
    exact hp
  · intro p z
    exact pairCoordinates_symm_apply (e p.val.val) (f p.val.val) (hdim p)
      (hpairs p).choose_spec.2.2.1 (hpairs p).choose_spec.2.2.2.1
      (hpairs p).choose_spec.2.2.2.2.1 z


theorem original_frame_near (q : S.normalReduction.neighborhood) :
    ∃ (V : TopologicalSpace.Opens (Completion.Ambient d)) (F : NativeLocalFrame S),
      q.val ∈ V ∧ (V : Set (Completion.Ambient d)) ⊆ S.normalReduction.neighborhood ∧
      ∀ p : ASDGeometry.Complement S.completion, p.val ∈ V → p ∈ F.domain := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := S.bundle.bundle.complexVectorBundle
  letI := S.bundle.bundle.realVectorBundle
  letI := S.bundle.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  obtain ⟨V,F,e,f,hq,hV,hcover,he,hf,hreconstruct⟩ := original_extended_frame_near S q
  exact ⟨V,F,hq,hV,hcover⟩

/-- The full nonvacuous pre-limit clause is constructed at every actual surface
point for every original smooth connection: actual frame, all small positive
meridians, and genuine endpoint transports. No limiting holonomy is asserted. -/
theorem original_frame_path_transport_family
    (hS : S.GeometryConditions) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (p : Completion.Surface d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ (F : NativeLocalFrame S) (r0 : ℝ)
      (H : ℝ → KnotHolonomy.Analysis.SU2AngularConnection.Matrix2), 0 < r0 ∧
      ∀ r : ℝ, 0 < r → r < r0 →
        ∃ (gamma : ℝ → ASDGeometry.Complement S.completion) (hgamma : ∀ t, gamma t ∈ F.domain),
          NativeMeridianRealizes S F p r gamma ∧
          ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma ∧ gamma 0 = gamma (2 * Real.pi) ∧
          ParallelTransportRelation (connectionPathCoefficient S A F gamma hgamma) (H r) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let q : S.normalReduction.neighborhood :=
    ⟨Completion.surfaceMap d p,S.normalReduction.contains_surface ⟨p,rfl⟩⟩
  obtain ⟨V,F,hq,hV,hcover⟩ := original_frame_near S q
  obtain ⟨r0,H,hr0,hfamily⟩ :=
    NativeNormalMeridianPaths.original_framed_transport_family S hS A p F V hq hcover
  exact ⟨F,r0,H,hr0,hfamily⟩

end KnotHolonomy.ContractRevision20261025.NativeNormalSmoothFrame

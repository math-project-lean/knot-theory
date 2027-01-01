import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08LocalEditGluing
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualInteriorLocalSameClass

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- Transport one local relative coordinate prism to the actual filled cap,
while leaving the remainder of the original map in place. The target
is the original cap interior throughout, not a double or a replacement. -/
theorem capInterior_glue_controlled_coordinate_edit
    (IM : ModelWithCorners ℝ E H)
    (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (p : CapFilledCarrier x d n)
    (f : C(M,ActualCapInterior x d n hn))
    {U K A B S : Set M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hA : IsOpen A) (hB : IsOpen B) (hBU : B ⊆ U)
    (q g : C(M,EuclideanSpace ℝ (Fin 4))) (P : q.Homotopy g)
    (J : CapFilledCarrier x d n → CapFilledCarrier x d n → Prop)
    (hJr : ∀ z, J z z) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    let e := extChartAt IC p
    (∀ a ∈ U, (f a).val ∈ e.source ∧ q a = e (f a).val) →
    (∀ t : I, ∀ a ∈ U, P (t,a) ∈ e.target ∧ e.symm (P (t,a)) ∉ actualBoundary x d n hn) →
    (∀ t : I, ∀ a ∈ U, a ∉ K ∨ a ∈ S → P (t,a) = q a) →
    (∀ t : I, ∀ a ∈ U, J (e.symm (P (t,a))) (f a).val) →
    ContMDiffOn IM IC ∞ (fun a => (f a).val) A →
    ContMDiffOn IM 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)) ∞ g ((A ∩ U) ∪ B) →
    ∃ (F : C(M,ActualCapInterior x d n hn)) (Q : f.Homotopy F),
      ContMDiffOn IM IC ∞ (fun a => (F a).val) (A ∪ B) ∧
      (∀ t : I, ∀ a : M, a ∉ K ∨ a ∈ S → Q (t,a)=f a) ∧
      (∀ t : I, ∀ a : M, J (Q (t,a)).val (f a).val) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let IC := modelWithCornersEuclideanHalfSpace 4
  let e := extChartAt IC p
  dsimp only
  intro hf hP hfix hJ hAold hg
  let L : C(I×U,ActualCapInterior x d n hn) :=
    ⟨fun z => ⟨e.symm (P (z.1,z.2.val)), (hP z.1 z.2.val z.2.property).2⟩,
      ((continuousOn_extChartAt_symm («I» := IC) p).comp_continuous
        (P.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
        (fun z => (hP z.1 z.2.val z.2.property).1)).subtype_mk _⟩
  have hLv (t : I) {a : M} (ha : a∈U) (he : P (t,a)=q a) :
      L (t,⟨a,ha⟩)=f a := by
    apply Subtype.ext
    change e.symm (P (t,a))=(f a).val
    rw [he,(hf a ha).2,e.left_inv (hf a ha).1]
  have hL (z : I×U) (hz : z.2.val∉K) : L z=f z.2.val :=
    hLv z.1 z.2.property (hfix z.1 z.2.val z.2.property (Or.inl hz))
  have hG := patchEdit_continuous hU hK hKU f L hL
  let F : C(M,ActualCapInterior x d n hn) := ⟨fun a => patchEdit f L (1,a),
    hG.comp (continuous_const.prodMk continuous_id)⟩
  let Q : f.Homotopy F :=
    { toFun := patchEdit f L
      continuous_toFun := hG
      map_zero_left := by
        intro a
        by_cases ha : a∈U
        · rw [patchEdit_mem f L 0 ha]
          exact hLv 0 ha (P.map_zero_left a)
        · exact patchEdit_outside f L hL 0 (fun h => ha (hKU h))
      map_one_left := fun _ => rfl }
  have hF (a : M) (ha : a∈U) : (F a).val=e.symm (g a) := by
    change (patchEdit f L (1,a)).val = _
    rw [patchEdit_mem f L 1 ha]
    change e.symm (P (1,a)) = _
    exact congrArg e.symm (P.map_one_left a)
  have hSg : ContMDiffOn IM IC ∞ (fun a => (F a).val) ((A ∩ U) ∪ B) := by
    have hsub : (A ∩ U) ∪ B ⊆ U := union_subset inter_subset_right hBU
    apply ((contMDiffOn_extChartAt_symm («I» := IC) p).comp hg ?_).congr
    · intro a ha
      exact hF a (hsub ha)
    · intro a ha
      change g a ∈ e.target
      have h1 : P (1,a) = g a := P.map_one_left a
      rw [←h1]
      exact (hP 1 a (hsub ha)).1
  refine ⟨F,Q,?_,?_,?_⟩
  · intro a ha
    have ho : IsOpen ((A ∩ U) ∪ B) := (hA.inter hU).union hB
    by_cases h : a∈(A ∩ U) ∪ B
    · exact (hSg.contMDiffAt (ho.mem_nhds h)).contMDiffWithinAt
    · have haA : a∈A := ha.elim id (fun hB => False.elim (h (Or.inr hB)))
      have haK : a∉K := fun hK => h (Or.inl ⟨haA,hKU hK⟩)
      apply ((hAold.contMDiffAt (hA.mem_nhds haA)).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hK.isOpen_compl.mem_nhds haK] with b hb
      exact congrArg Subtype.val (patchEdit_outside f L hL 1 hb)
  · intro t a ha
    by_cases hu : a∈U
    · change patchEdit f L (t,a)=_
      rw [patchEdit_mem f L t hu]
      exact hLv t hu (hfix t a hu ha)
    · exact patchEdit_outside f L hL t (fun h => hu (hKU h))

  · intro t a
    change J (patchEdit f L (t,a)).val (f a).val
    by_cases hu : a∈U
    · rw [patchEdit_mem f L t hu]
      exact hJ t a hu
    · rw [patchEdit_outside f L hL t (fun h => hu (hKU h))]
      exact hJr _
      
#print axioms capInterior_glue_controlled_coordinate_edit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08

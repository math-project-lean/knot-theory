import KnotHolonomy.ProofExecution20261113.S4OriginalNativeSU2HasFiniteIsometricEmbedding
import KnotHolonomy.ProofExecution20261113.OriginalSU2ChartTransportPreservesTheConnectionLaws

noncomputable section
open Set Bundle Manifold KnotHolonomy.ProofExecution20261113 KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff _root_.Topology InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisConnectionFormsExtendAcrossTheSameCoarseAtlas

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B894:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f588e4ae84c7_B894_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B894" then
    IO.FS.withFile "B894_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open Filter Function
open scoped BigOperators

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Domain := S4StereographicMetric.E4
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Covector (p : Sphere) := TangentSpace (𝓡 4) p →L[ℝ] ℂ
private abbrev Section := (p : Sphere) → Covector p
private abbrev Form := Fin 2 → Fin 2 → Section
private abbrev SectionBundle := Bundle.TotalSpace (Domain →L[ℝ] ℂ) Covector

private def sectionMap (s : Section) (p : Sphere) : SectionBundle := ⟨p,s p⟩

private abbrev SmoothAt (s : Section) (p : Sphere) :=
  ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Domain →L[ℝ] ℂ)) ∞ (sectionMap s) p

private def sectionCoords (p q : Sphere) (L : Covector q) : Domain →L[ℝ] ℂ :=
  L.comp ((trivializationAt Domain (TangentSpace (𝓡 4)) p).symmL ℝ q)

private theorem smoothSectionAt_iff (s : Section) (p : Sphere) :
    SmoothAt s p ↔ ContMDiffAt (𝓡 4) 𝓘(ℝ,Domain →L[ℝ] ℂ) ∞
      (fun q => sectionCoords p q (s q)) p := by
  have h := contMDiffAt_hom_bundle (IB := 𝓡 4) (IM := 𝓡 4) (n := ∞)
    (F₁ := Domain) (F₂ := ℂ) (E₁ := TangentSpace (𝓡 4)) (E₂ := Bundle.Trivial Sphere ℂ)
    (sectionMap s) (x₀ := p)
  have hId : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun q : Sphere => q) p := contMDiffAt_id
  simpa [sectionMap, sectionCoords, ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt', hId] using h

private theorem smoothDerivativeSection {f : Sphere → ℂ} {p : Sphere}
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f p) :
    SmoothAt (fun q => mfderiv (𝓡 4) 𝓘(ℝ,ℂ) f q) p := by
  apply (smoothSectionAt_iff _ p).2
  have hd := hf.mfderiv_const (m := ∞) (by simp)
  have he : inTangentCoordinates (𝓡 4) 𝓘(ℝ,ℂ) id f (mfderiv (𝓡 4) 𝓘(ℝ,ℂ) f) p =
      fun q => sectionCoords p q (mfderiv (𝓡 4) 𝓘(ℝ,ℂ) f q) := by
    funext q
    simp only [inTangentCoordinates,ContinuousLinearMap.inCoordinates,id_eq,
      TangentBundle.continuousLinearMapAt_model_space,sectionCoords]
    ext z
    rfl
  rw [he] at hd
  exact hd

private theorem smoothComplexScaledSection {c : Sphere → ℂ} {s : Section} {p : Sphere}
    (hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ c p) (hs : SmoothAt s p) :
    SmoothAt (fun q => c q • s q) p := by
  apply (smoothSectionAt_iff _ p).2
  have hmul : ContDiff ℝ ∞
      (fun t : ℂ × (Domain →L[ℝ] ℂ) => t.1 • t.2) := contDiff_fst.smul contDiff_snd
  have hPair : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ × (Domain →L[ℝ] ℂ)) ∞
      (fun q => (c q,sectionCoords p q (s q))) p :=
    (contMDiffAt_prod_module_iff _).2 ⟨hc,(smoothSectionAt_iff s p).mp hs⟩
  exact hmul.contMDiff.contMDiffAt.comp p hPair

private theorem smoothSectionSum {κ : Type u} (F : Finset κ) (s : κ → Section) (p : Sphere)
    (h : ∀ j ∈ F, SmoothAt (s j) p) :
    SmoothAt (fun q => ∑ j ∈ F, s j q) p :=
  ContMDiffAt.sum_section h

private theorem smoothWeightedSection {U V : Set Sphere}
    {w : Sphere → ℝ} (hw : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ w) (hSupport : tsupport w ⊆ V)
    {s : Section} (hs : ∀ p ∈ U ∩ V, SmoothAt s p) (p : Sphere) (hp : p ∈ U) :
    SmoothAt (fun q => w q • s q) p := by
  by_cases hv : p ∈ V
  · exact hw.contMDiffAt.smul_section (hs p ⟨hp,hv⟩)
  · have hc : p ∈ (tsupport w)ᶜ := fun h => hv (hSupport h)
    apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := Domain →L[ℝ] ℂ)
      (E := Covector) (n := ∞) ℝ).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hc] with q hq
    have hz := image_eq_zero_of_notMem_tsupport hq
    have hZero : w q • s q = (0 : Covector q) := hz ▸ zero_smul ℝ (s q)
    exact congrArg (fun L : Covector q => (⟨q,L⟩ : SectionBundle)) hZero

run_cmd recordBoundary "EXACT_COTANGENT_DERIVATIVE_AND_WEIGHTED_SECTIONS"

private def value (a : Form) (p : Sphere) (v : TangentSpace (𝓡 4) p) : Mat :=
  Matrix.of (fun j k : Fin 2 => a j k p v)

private def transportForm {ι : Type u} (g : ι → ι → Sphere → Mat)
    (i j : ι) (a : Form) : Form :=
  fun r c p => ∑ k : Fin 2, g j i p r k •
    ((∑ l : Fin 2, g i j p l c • a k l p) +
      (show Covector p from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun q => g i j q k c) p))

private theorem transportFormValue {ι : Type u} (g : ι → ι → Sphere → Mat) (i j : ι)
    (a : Form) (p : Sphere) (v : TangentSpace (𝓡 4) p) :
    value (transportForm g i j a) p v = g j i p *
      (value a p v * g i j p + Matrix.of (fun k l : Fin 2 =>
        (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun q => g i j q k l) p v))) := by
  apply Matrix.ext
  intro r c
  simp only [value,transportForm,Matrix.of_apply,sum_apply,
    smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.add_apply]
  congr 1
  funext k
  congr 2
  let d : Covector p := mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun q => g i j q k c) p
  let ev : Covector p →+ ℂ :=
    { toFun := fun L => L v
      map_zero' := rfl
      map_add' := fun L M => rfl }
  change ev ((∑ l : Fin 2, g i j p l c • a k l p) + d) =
    (∑ l : Fin 2, a k l p v * g i j p l c) + ev d
  rw [map_add,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  change g i j p l c * a k l p v = a k l p v * g i j p l c
  exact mul_comm _ _

private theorem transportFormSmoothAt {ι : Type u} (g : ι → ι → Sphere → Mat) {i j : ι}
    {p : Sphere} {a : Form}
    (hg : ∀ r c : Fin 2, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => g i j q r c) p)
    (hg' : ∀ r c : Fin 2, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => g j i q r c) p)
    (ha : ∀ r c : Fin 2, SmoothAt (a r c) p) (r c : Fin 2) :
    SmoothAt (transportForm g i j a r c) p := by
  apply smoothSectionSum Finset.univ
  intro k _
  apply smoothComplexScaledSection (hg' r k)
  have hInner : SmoothAt (fun q => ∑ l : Fin 2, g i j q l c • a k l q) p := by
    apply smoothSectionSum Finset.univ
    intro l _
    exact smoothComplexScaledSection (hg l c) (ha k l)
  exact hInner.add_section (smoothDerivativeSection (hg k c))

private theorem sumFormValue {ι : Type u} (F : Finset ι) (w : ι → Sphere → ℝ) (a : ι → Form)
    (p : Sphere) (v : TangentSpace (𝓡 4) p) :
    value (fun r c q => ∑ j ∈ F, w j q • a j r c q) p v =
      ∑ j ∈ F, w j p • value (a j) p v := by
  apply Matrix.ext
  intro r c
  simp only [value,Matrix.of_apply,sum_apply,smul_apply,
    Matrix.sum_apply,Matrix.smul_apply]

run_cmd recordBoundary "ENTRYWISE_SMOOTH_AFFINE_TRANSPORT_AND_FINITE_VALUE"

private theorem axisPartition {ι : Type u} (U : ι → Set Sphere)
    (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ p : Sphere, ∃ i, p ∈ U i)
    (C : Set Sphere) (J : Set ι) (hC : IsClosed C) (hAxis : ∀ p ∈ C, ∃ i ∈ J, p ∈ U i) :
    ∃ (ρ : SmoothPartitionOfUnity ι (𝓡 4) Sphere univ) (F : Finset ι) (W : Set Sphere),
      IsOpen W ∧ C ⊆ W ∧ (∀ p : Sphere, ∑ j ∈ F, ρ j p = 1) ∧
      (∀ j, tsupport (ρ j) ⊆ U j) ∧
      ∀ j ∈ F, j ∉ J → ∀ p ∈ W, ρ j p = 0 := by
  classical
  let V (j : ι) : Set Sphere := if j ∈ J then U j else U j \ C
  have ho (j : ι) : IsOpen (V j) := by
    by_cases hj : j ∈ J
    · simpa [V,hj] using hOpen j
    · simpa [V,hj] using (hOpen j).sdiff hC
  have hcov : (univ : Set Sphere) ⊆ ⋃ j, V j := by
    intro x _
    by_cases hx : x ∈ C
    · obtain ⟨j,hj,hxj⟩ := hAxis x hx
      exact mem_iUnion_of_mem j (by simpa [V,hj] using hxj)
    · obtain ⟨j,hxj⟩ := hCover x
      exact mem_iUnion_of_mem j (by by_cases hj : j ∈ J <;> simp [V,hj,hxj,hx])
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ V ho hcov
  have hfin : {j | (tsupport (ρ j)).Nonempty}.Finite := ρ.locallyFinite.closure.finite_nonempty_of_compact
  let F := hfin.toFinset
  let F₀ := F.filter (fun j => j ∉ J)
  let W := (⋃ j ∈ F₀, tsupport (ρ j))ᶜ
  refine ⟨ρ,F,W,(isClosed_biUnion_finset fun j _ => isClosed_tsupport (ρ j)).isOpen_compl,?_,?_,?_,?_⟩
  · intro x hx hxBad
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hxBad
    have hn : j ∉ J := (Finset.mem_filter.mp hj).2
    have hsub : x ∈ U j \ C := by simpa [V,hn] using hρ j hxj
    exact hsub.2 hx
  · intro p
    have hsub : Function.support (fun j => ρ j p) ⊆ (F : Set ι) := by
      intro j hj
      exact hfin.mem_toFinset.mpr ⟨p,subset_closure hj⟩
    rw [←finsum_eq_finsetSum_of_support_subset _ hsub]
    exact ρ.sum_eq_one (mem_univ _)
  · intro j
    exact (hρ j).trans (by by_cases hj : j ∈ J <;> simp [V,hj])
  · intro j hj hn p hp
    have hj' : j ∈ F₀ := Finset.mem_filter.mpr ⟨hj,hn⟩
    exact image_eq_zero_of_notMem_tsupport (fun h => hp (mem_iUnion₂.mpr ⟨j,hj',h⟩))

run_cmd recordBoundary "FINITE_SUBORDINATE_PARTITION_AVOIDING_THE_CLOSED_AXIS"

theorem the_original_axis_connection_forms_extend_across_the_same_coarse_atlas :
let S := S4StereographicMetric.S4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
∀ (ι : Type u) (U : ι → Set S) (g : ι → ι → S → K),
  (∀ i, IsOpen (U i)) → (∀ p : S, ∃ i, p ∈ U i) →
  (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g i j p a b) (U i ∩ U j)) →
  (∀ i j p, p ∈ U i ∩ U j → g i j p ∈ G) →
  (∀ i p, p ∈ U i → g i i p = 1) →
  (∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k → g j k p * g i j p = g i k p) →
  let dg := fun (i j : ι) (p : S) (v : TangentSpace (𝓡 4) p) =>
    Matrix.of (fun a b : Fin 2 =>
      (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun x => g i j x a b) p v));
  let E4 := S4StereographicMetric.E4;
  let Form := Fin 2 → Fin 2 → (p : S) → TangentSpace (𝓡 4) p →L[ℝ] ℂ;
  let val := fun (a : Form) (p : S) (v : TangentSpace (𝓡 4) p) =>
    Matrix.of (fun j k : Fin 2 => a j k p v);
  let Smooth := fun (a : Form) (O : Set S) =>
    ∀ j k : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,E4 →L[ℝ] ℂ)) ∞
      (fun p => (⟨p,a j k p⟩ :
        Bundle.TotalSpace (E4 →L[ℝ] ℂ) (fun p : S => TangentSpace (𝓡 4) p →L[ℝ] ℂ))) O;
  let Lie := fun (a : Form) (O : Set S) =>
    ∀ p ∈ O, ∀ v : TangentSpace (𝓡 4) p,
      (val a p v).conjTranspose = -(val a p v) ∧ Matrix.trace (val a p v) = 0;
  let Changes := fun (a : ι → Form) (i j : ι) =>
    ∀ p ∈ U i ∩ U j, ∀ v : TangentSpace (𝓡 4) p,
      dg i j p v = g i j p * val (a i) p v - val (a j) p v * g i j p;
  ∀ (C : Set S) (J : Set ι), IsClosed C → (∀ p ∈ C, ∃ i ∈ J, p ∈ U i) →
    ∀ (a : ι → Form),
      (∀ i ∈ J, Smooth (a i) (U i) ∧ Lie (a i) (U i)) →
      (∀ i ∈ J, ∀ j ∈ J, Changes a i j) →
      ∃ (W : Set S) (A : ι → Form),
        IsOpen W ∧ C ⊆ W ∧
        (∀ i, Smooth (A i) (U i) ∧ Lie (A i) (U i)) ∧
        (∀ i j, Changes A i j) ∧
        ∀ i ∈ J, ∀ p ∈ W ∩ U i, ∀ v : TangentSpace (𝓡 4) p,
          val (A i) p v = val (a i) p v := by
  intro S K G ι U g hOpen hCover hSmooth hSU hId hComposition dg E4 Form val Smooth Lie
    Changes C J hC hAxis a ha hChanges
  classical
  obtain ⟨ρ,F,W,hW,hCW,hSum,hSupport,hAvoid⟩ := axisPartition U hOpen hCover C J hC hAxis
  obtain ⟨hTransportSign,_,hTransportCompose,hTransportLie⟩ :=
    OriginalSU2ChartTransportPreservesTheConnectionLaws.the_original_SU2_chart_transport_preserves_the_connection_laws
      ι U g hOpen hCover hSmooth hSU hId hComposition
  let seed (j : ι) : Form := if j ∈ J then a j else 0
  let T (i j : ι) : Form := transportForm g i j (seed j)
  let A (i : ι) : Form := fun r c p => ∑ j ∈ F, ρ j p • T i j r c p
  let transport (i j : ι) (p : S) (v : TangentSpace (𝓡 4) p) (B : K) : K :=
    g j i p * (B * g i j p + dg i j p v)
  let X (i j : ι) (p : S) (v : TangentSpace (𝓡 4) p) : K := transport i j p v (val (seed j) p v)
  have hValue (i : ι) (p : S) (v : TangentSpace (𝓡 4) p) :
      val (A i) p v = ∑ j ∈ F, ρ j p • X i j p v := by
    change value (A i) p v = _
    rw [sumFormValue F (fun j q => ρ j q) (T i)]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun M : K => ρ j p • M) (transportFormValue g i j (seed j) p v)
  have hSeedSmooth (j : ι) (p : S) (hp : p ∈ U j) (r c : Fin 2) : SmoothAt (seed j r c) p := by
    by_cases hj : j ∈ J
    · change SmoothAt ((if j ∈ J then a j else 0) r c) p
      rw [ite_eq_left hj]
      exact (((ha j hj).1 r c) p hp).contMDiffAt ((hOpen j).mem_nhds hp)
    · change SmoothAt ((if j ∈ J then a j else 0) r c) p
      rw [ite_eq_right hj]
      exact Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := Domain →L[ℝ] ℂ)
        (E := Covector) (n := ∞) ℝ
  have hSeedLie (j : ι) (p : S) (hp : p ∈ U j) (v : TangentSpace (𝓡 4) p) :
      (val (seed j) p v).conjTranspose = -(val (seed j) p v) ∧
        Matrix.trace (val (seed j) p v) = 0 := by
    by_cases hj : j ∈ J
    · simpa only [seed,ite_eq_left hj] using (ha j hj).2 p hp v
    · have hz : val (seed j) p v = 0 := by
        apply Matrix.ext
        intro r c
        simp [val,seed,hj]
        change (0 : Covector p) v = (0 : ℂ)
        rfl
      simp [hz]
  have hSupportPoint (j : ι) (p : S) (h : ρ j p ≠ 0) : p ∈ U j :=
    hSupport j (subset_closure h)
  refine ⟨W,A,hW,hCW,?_,?_,?_⟩
  · intro i
    constructor
    · intro r c p hp
      apply ContMDiffAt.contMDiffWithinAt
      change SmoothAt (A i r c) p
      apply smoothSectionSum F
      intro j _
      apply smoothWeightedSection (U := U i) (V := U j) (ρ j).contMDiff (hSupport j) _ p hp
      intro q hq
      have hqij := ((hOpen i).inter (hOpen j)).mem_nhds hq
      have hqji := ((hOpen j).inter (hOpen i)).mem_nhds (show q ∈ U j ∩ U i from ⟨hq.2,hq.1⟩)
      apply transportFormSmoothAt g
      · intro a b
        exact (hSmooth i j a b).contMDiffAt hqij
      · intro a b
        exact (hSmooth j i a b).contMDiffAt hqji
      · exact hSeedSmooth j q hq.2
    · intro p hp v
      have hTerm (j : ι) :
          (ρ j p • X i j p v).conjTranspose = -(ρ j p • X i j p v) ∧
            Matrix.trace (ρ j p • X i j p v) = 0 := by
        by_cases hz : ρ j p = 0
        · simp [hz]
        · have hj := hSupportPoint j p hz
          have hV := hSeedLie j p hj v
          have hs : (X i j p v).conjTranspose = -(X i j p v) ∧ Matrix.trace (X i j p v) = 0 :=
            hTransportLie i j p ⟨hp,hj⟩ v (val (seed j) p v) hV.1 hV.2
          constructor
          · rw [Matrix.conjTranspose_smul,star_trivial,hs.1,smul_neg]
          · rw [Matrix.trace_smul,hs.2,smul_zero]
      constructor
      · rw [hValue,Matrix.conjTranspose_sum,←Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun j _ => (hTerm j).1)
      · rw [hValue,Matrix.trace_sum]
        exact Finset.sum_eq_zero (fun j _ => (hTerm j).2)
  · intro i j p hp v
    have hTerm (k : ι) :
        g i j p * (ρ k p • X i k p v) - (ρ k p • X j k p v) * g i j p =
          ρ k p • dg i j p v := by
      by_cases hz : ρ k p = 0
      · simp [hz]
      · have hk := hSupportPoint k p hz
        have he : transport i j p v (X j k p v) = X i k p v :=
          hTransportCompose i j k p hp.1 hp.2 hk v (val (seed k) p v)
        have hsign : g i j p * transport i j p v (X j k p v) - X j k p v * g i j p = dg i j p v :=
          hTransportSign i j p hp v (X j k p v)
        rw [he] at hsign
        rw [mul_smul_comm,smul_mul_assoc,←smul_sub,hsign]
    change dg i j p v = g i j p * val (A i) p v - val (A j) p v * g i j p
    rw [hValue,hValue,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
    calc
      dg i j p v = (∑ k ∈ F, ρ k p) • dg i j p v := by rw [hSum,one_smul]
      _ = ∑ k ∈ F, ρ k p • dg i j p v := Finset.sum_smul
      _ = _ := Finset.sum_congr rfl (fun k _ => (hTerm k).symm)
  · intro i hi p hp v
    rw [hValue]
    calc
      (∑ k ∈ F, ρ k p • X i k p v) = ∑ k ∈ F, ρ k p • val (a i) p v := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hz : ρ k p = 0
        · simp [hz]
        · have hkJ : k ∈ J := by
            by_contra hn
            exact hz (hAvoid k hk hn p hp.1)
          have hkp := hSupportPoint k p hz
          have hNear : X i k p v = val (a i) p v := by
            have hcompat := hChanges i hi k hkJ p ⟨hp.2,hkp⟩ v
            have hinv : g k i p * g i k p = 1 :=
              (hComposition i k i p hp.2 hkp hp.2).trans (hId i p hp.2)
            change g k i p * (val (seed k) p v * g i k p + dg i k p v) = _
            have hseed : seed k = a k := by simp [seed,hkJ]
            rw [hseed,hcompat]
            calc
              _ = g k i p * (g i k p * val (a i) p v) := by congr 1; abel
              _ = val (a i) p v := by rw [←mul_assoc,hinv,one_mul]
          exact congrArg (fun M : K => ρ k p • M) hNear
      _ = (∑ k ∈ F, ρ k p) • val (a i) p v := Finset.sum_smul.symm
      _ = _ := by rw [hSum,one_smul]

run_cmd recordBoundary "SAME_ATLAS_GLOBAL_LAWS_AND_EXACT_AXIS_VALUES"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAxisConnectionFormsExtendAcrossTheSameCoarseAtlas

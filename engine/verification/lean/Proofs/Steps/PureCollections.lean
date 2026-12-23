module
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.KeyedRows

@[expose] public section

namespace Lemma.Link

open Lemma.Proofs

theorem Pure.dedup_proof : Pure.dedup := by
  intro ctx heap c os xs env represented
  have room := env.2.2.2.2.1.slack
  obtain ⟨all,run,rep,unique⟩ :=
    s1_spec_exists (s1_all_sources env.2.2.1 (by omega) os represented)
  exact ⟨all,run,s1_srcs_ids rep,unique⟩

theorem Pure.parseRows_proof : Pure.parseRows := by
  intro ctx heap c vs xs env represented
  obtain ⟨result,run,post⟩ := kd_parse_rows_spec ctx heap c.prog env.1 vs xs represented
  refine ⟨result,run,?_⟩
  generalize c.prog.parseRows xs.length xs = parsed at post ⊢
  cases result <;> cases parsed <;> first | exact post | exact post.1

end Lemma.Link

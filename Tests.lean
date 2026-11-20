import AccountingCore

open AccountingCore

def cash : Key := ⟨"cash", "JPY"⟩
def capital : Key := ⟨"capital", "JPY"⟩
def sales : Key := ⟨"sales", "JPY"⟩
def sample : Input :=
  { units := [⟨"JPY", 0⟩], opening := [⟨cash, 100⟩, ⟨capital, -100⟩],
    entries := [⟨"sale-1", [⟨cash, 30⟩, ⟨sales, -30⟩]⟩] }

#guard (rowFor sample cash).closing == 130
#guard (rowFor sample cash).debit == 30
#guard (rowFor sample sales).credit == 30

private def sampleResult := calculate sample
#guard checkResult sample sampleResult
#guard !checkResult sample { sampleResult with rows := [] }
#guard !checkResult sample { sampleResult with rows := sampleResult.rows ++ sampleResult.rows }
#guard !checkResult sample { sampleResult with carryForward := [] }
#guard checkResult sample { rows := sampleResult.rows.reverse,
                            carryForward := sampleResult.carryForward.reverse }
#guard net (reversePostings [⟨cash, 30⟩, ⟨sales, -30⟩]) cash == -30
#guard unitTotal [⟨⟨"cash", "JPY"⟩, 10⟩, ⟨⟨"cash", "USD"⟩, -10⟩] "JPY" == 10

def main : IO Unit := IO.println "Core examples and rejection cases passed."

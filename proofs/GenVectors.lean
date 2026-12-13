import AuthSpec
def main : IO Unit := do
  for (name, text) in AuthSpec.allGenerated do
    IO.FS.writeFile ("../test/" ++ name) text
